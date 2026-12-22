import Paper.Sections.FrontBudget
import Paper.Sections.Hugoniot
import Paper.Sections.ShockEntropy
import Paper.Sections.EntropySegment
import Paper.Sections.Crossings

open Set Metric
namespace Glass

variable {γ L ρ b : ℝ} {u p : State}

theorem reach_shock (hg : 1 < γ) (hp : Physical γ u)
    (hL : 0 < L) (hb : 0 ≤ b)
    (hr : ‖u-p‖ + 2*‖shockState γ u b - u‖ ≤ ρ) :
    Reach γ L (L / shockSpeed γ u b) p ρ (const u) (shockState γ u b) := by
  have hs := shockSpeed_pos hg hp b
  have ht := div_pos hL hs
  obtain ⟨hi,hf⟩ := front_ends (L := L) hs (shockState γ u b) u
  refine ⟨ht,shockState_physical hg hp b,_,front_admissible hL ht
    (shockState_physical hg hp b) hp 0 (shockState_rh hg hp b) ?_,
    front_budget hL hs ?_,hi,hf⟩
  · intro E Q hq
    exact shock_entropy hg hp ((shockState_smooth hg hp).differentiable (by decide))
      ((shockSpeed_smooth hg u).differentiable (by decide)) (shockSpeed_strictMono hg hp).monotone
      (shockState_zero hg hp) (shockState_physical hg hp) (shockState_rh hg hp) hq hb
  · have h := dist_triangle (shockState γ u b) u p
    simp only [dist_eq_norm] at h
    rw [← le_sub_iff_add_le, max_le_iff]
    constructor <;> linarith [norm_nonneg (shockState γ u b - u)]

/-- Only the zero entropy part of the transfer problem. -/
def IsoControl : Prop :=
  ∀ γ : ℝ, 1 < γ → ∀ K : Set State, IsCompact K → K ⊆ {p | Physical γ p} →
    ∃ c r A : ℝ, 0 < c ∧ 0 < r ∧ 0 < A ∧
    ∀ p ∈ K, ∀ L ρ : ℝ, 0 < L → 0 < ρ → ρ ≤ r →
    ∀ u v : State, Physical γ u → Physical γ v → ‖u-p‖ ≤ c*ρ → ‖v-p‖ ≤ c*ρ →
    entropy γ v = entropy γ u → Reach γ L (A*L) p ρ (const u) v

theorem shock_step (iso : IsoControl) (hg : 1 < γ) {K : Set State}
    (hK : IsCompact K) (hk : K ⊆ {p | Physical γ p}) :
    ∃ c r A : ℝ, 0 < c ∧ 0 < r ∧ 0 < A ∧
    ∀ p ∈ K, ∀ L ρ b : ℝ, 0 < L → 0 < ρ → ρ ≤ r → 0 ≤ b → b ≤ c*ρ →
    ∀ u v : State, Physical γ u → Physical γ v → ‖u-p‖ ≤ c*ρ → ‖v-p‖ ≤ c*ρ →
    entropy γ v = entropy γ u + jump γ b → Reach γ L (A*L) p ρ (const u) v := by
  obtain ⟨D,d,hd,hD,hsub,hcol⟩ := compact_collar hg hK hk
  obtain ⟨l,C,hl,hC,hs⟩ := shock_uniform hg hD hsub
  obtain ⟨a,R,A,ha,hR,hA,hiso⟩ := iso γ hg K hK hk
  let c := min 1 a / (1+2*C)
  have hc : 0 < c := by unfold c; positivity
  have he : (1+2*C)*c = min 1 a := mul_div_cancel₀ _ (by positivity : 1+2*C ≠ 0)
  have hc1 : c ≤ 1 := by nlinarith [min_le_left (1:ℝ) a]
  have hca : c ≤ a := by nlinarith [min_le_right (1:ℝ) a]
  refine ⟨c,min R (min d 1),l⁻¹+A,hc,by positivity,by positivity,?_⟩
  intro p hp L ρ b hL hρ hr hb hb' u v hu hv hx hy hv'
  obtain ⟨hρR,hρd,hρ1⟩ := show ρ ≤ R ∧ ρ ≤ d ∧ ρ ≤ 1 by simpa [le_min_iff] using hr
  have hcρ := mul_le_of_le_one_left hρ.le hc1
  have hud : u ∈ D := hcol p hp (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hx.trans (hcρ.trans hρd)))
  obtain ⟨hmin,_,hs'⟩ := hs u hud b ⟨hb,hb'.trans (hcρ.trans hρ1)⟩
  have hw : ‖u-p‖ + 2*‖shockState γ u b - u‖ ≤ min 1 a * ρ := by
    rw [← he]
    linarith [hs'.trans (mul_le_mul_of_nonneg_left hb' hC.le)]
  have hi := reach_shock hg hu hL hb (hw.trans (mul_le_of_le_one_left hρ.le (min_le_left _ _)))
  have ht : ‖shockState γ u b - p‖ ≤ a * ρ := by
    rw [← dist_eq_norm]
    apply (dist_triangle _ u _).trans
    simp only [dist_eq_norm]
    linarith [hw.trans (mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) a) hρ.le),
      norm_nonneg (shockState γ u b - u)]
  have hq := hiso p hp L ρ hL hρ hρR _ v (shockState_physical hg hu b) hv ht
    (hy.trans (mul_le_mul_of_nonneg_right hca hρ.le)) (hv'.trans (shockState_entropy hg hu b).symm)
  apply reach_wait hg hL (reach_trans hg hi hq)
  rw [add_mul, mul_comm l⁻¹, ← div_eq_mul_inv]
  exact add_le_add (div_le_div_of_nonneg_left hL.le hl hmin) le_rfl

end Glass
