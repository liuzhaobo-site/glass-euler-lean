import Liu12
import UniformBV12

/-! Quantitative estimate at a shock, uniform in a common neighbourhood
of the compact set of reference states. -/
noncomputable section
open Set Metric
namespace Glass.JumpSign12
open New12

def AcousticEstimate (γ r C : ℝ) (p : State) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ r → ∀ u ∈ closedBall p ρ, ∀ v ∈ closedBall p ρ,
  ∀ s : ℝ, u ≠ v → s • (v-u) = flux γ v - flux γ u →
    let b := |Real.log (pressure γ v) - Real.log (pressure γ u)|
    0 < b → |s| * jump γ b / b ≤ C*ρ^2

theorem compact_acoustic {γ : ℝ} (hg : 1 < γ) {K : Set State} (hc : IsCompact K)
    (hk : K ⊆ {p | Physical γ p}) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ p ∈ K,
      closedBall p r ⊆ {u | Physical γ u} ∧ AcousticEstimate γ r C p := by
  obtain ⟨r,hr,hball⟩ := hc.exists_cthickening_subset_open (physical_open hg) hk
  let q : State → ℝ := fun u => Real.log (pressure γ u)
  have hq : ContDiffOn ℝ 1 q {u | Physical γ u} :=
    ((pressure_smooth γ).log (fun _ h => h.2.ne')).of_le (by decide)
  obtain ⟨J,hJ⟩ := ((hq.locallyLipschitzOn (physical_convex hg)).mono hball).exists_lipschitzOnWith_of_compact
    hc.cthickening
  have hf : ContDiffOn ℝ 1 (flux γ) {u | Physical γ u} := (flux_smooth γ).of_le (by decide)
  obtain ⟨F,hF⟩ := ((hf.locallyLipschitzOn (physical_convex hg)).mono hball).exists_lipschitzOnWith_of_compact
    hc.cthickening
  let D := 2*((J:ℝ)+1)
  have hD : 0 < D := by unfold D; positivity
  have hγ := shockCoeff_pos hg
  refine ⟨min r ((1/2)/D),((F:ℝ)+1)*(2*shockCoeff γ/3)*D^2,by positivity,by positivity,?_⟩
  intro p hp
  have hx := closedBall_subset_cthickening hp r
  refine ⟨(closedBall_subset_closedBall (min_le_left _ _)).trans (hx.trans hball),?_⟩
  intro ρ hρ hr' u hu v hv s hn he b hb
  obtain ⟨hs,hd⟩ := le_min_iff.mp hr'
  have hy := (closedBall_subset_closedBall hs).trans hx
  have hspeed : |s| ≤ (F:ℝ)+1 := by
    have h := hF.dist_le_mul v (hy hv) u (hy hu)
    rw [dist_eq_norm,← he,norm_smul,Real.norm_eq_abs,dist_eq_norm] at h
    have hp : 0 < ‖v-u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn))
    exact (le_of_mul_le_mul_right h hp).trans (le_add_of_nonneg_right zero_le_one)
  have hdist : dist v u ≤ 2*ρ := by
    rw [two_mul]
    exact (dist_triangle v p u).trans (add_le_add (mem_closedBall.mp hv)
      (by rw [dist_comm]; exact mem_closedBall.mp hu))
  have hb' : b ≤ D*ρ := by
    have h := hJ.dist_le_mul v (hy hv) u (hy hu)
    rw [Real.dist_eq] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hdist J.coe_nonneg).trans
      (by unfold D; linarith only [hρ]))
  have hsmall : b ≤ 1/2 := hb'.trans ((mul_comm D ρ).trans_le ((le_div_iff₀ hD).mp hd))
  have hfactor : 0 ≤ 2*shockCoeff γ/3 := by positivity
  calc
    |s| * jump γ b / b ≤ |s| * (2*shockCoeff γ/3) * b^2 := by
      rw [div_le_iff₀ hb]
      exact (mul_le_mul_of_nonneg_left (jump_bounds hg hb hsmall).2 (abs_nonneg s)).trans_eq (by ring)
    _ ≤ (((F:ℝ)+1)*(2*shockCoeff γ/3)) * (D*ρ)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hspeed hfactor)
        (pow_le_pow_left₀ hb.le hb' _) (sq_nonneg _) (by positivity)
    _ = _ := by ring

end Glass.JumpSign12
