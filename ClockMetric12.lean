import ClockPlan12
import SmallComparison12

/-! The whole-line comparison constant is uniform in the two clock
origins, the initial support width and the finite resolution. -/
noncomputable section
open Set Real MeasureTheory
namespace Glass.MixedGrid12
open New12 Initial12 Evolution12 Evolution12.Run

def Later (γ H : ℝ) (K : Set Point) (T : ℝ) :=
  ∀ {X δ B δ' B' : ℝ} {U V : Path}, Actual γ X H δ B K U → Actual γ X H δ' B' K V →
    ∀ u v t : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ t → u+t ≤ 8 → v+t ≤ 8 →
      whole (U (u+t)) (V (v+t)) ≤ T*(whole (U u) (V v) + (δ+B) + (δ'+B'))

variable {γ κ T M D ρ L W : ℝ} {K : Set Point} (e : LocalMetric γ ρ κ D M T K)

include e in
theorem LocalMetric.later (hg : 1 < γ) (hw : WaveConstant γ W K)
    (hL : L ≤ 1) (hρ : (W+1)*L ≤ ρ) (hc : κ*(L+L) ≤ 1) :
    Later γ L K (2*M+8*(D*T)) := by
  rintro X δ B δ' B' U V ⟨G,ι,fi,de,C,A,m,a,ha,hA,hu⟩
    ⟨H,η,fj,df,C',A',m',b,hb,hA',hv⟩ u v t hu₀ hv₀ ht hu₁ hv₁
  have h₀ := hw.1
  have ha' := (mul_le_mul_of_nonneg_left (ha.trans hA) (show 0 ≤ W+1 by positivity)).trans hρ
  have hb' := (mul_le_mul_of_nonneg_left (hb.trans hA') (show 0 ≤ W+1 by positivity)).trans hρ
  have hc' := (mul_le_mul_of_nonneg_left (add_le_add (ha.trans hA) (hb.trans hA')) e.reserve).trans hc
  have h := (e.one a b hw ha' hb' hu.1 hv.1 hc').scaled e.scale
  have hp := h.later hu hv hg (zero_scale e.zero D) (e.equiv a b hw ha' hb') (hA.trans hL)
    (hA'.trans hL) (mul_nonneg e.scale.le e.charge.le) e.reserve hc'
    hu₀ hv₀ t ht hu₁ hv₁
  refine hp.trans ?_
  have he (f : SliceFront) : 0 ≤ f.extra := by cases f <;> simp [SliceFront.extra]
  have hB := (Finset.sum_nonneg (fun i _ => he ((G.b 0).f i))).trans
    (hu.2.2.2.2 0 (Nat.zero_le _)).2.2.2.1
  have hB' := (Finset.sum_nonneg (fun i _ => he ((H.b 0).f i))).trans
    (hv.2.2.2.2 0 (Nat.zero_le _)).2.2.2.1
  have hr := add_nonneg (add_nonneg hu.1 hB) (add_nonneg hv.1 hB')
  have hz : 0 ≤ Evolution12.whole (U u) (V v) := integral_nonneg (fun _ => norm_nonneg _)
  have hT := mul_nonneg e.scale.le e.charge.le
  linarith only [mul_le_mul_of_nonneg_left (show t ≤ 8 by linarith) (mul_nonneg hT hr),
    mul_nonneg e.factor hr,mul_nonneg hT hz]

include e in
theorem LocalMetric.small_later (hg : 1 < γ) (hr : 0 < ρ) (hk : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ ∀ L : ℝ, 0 < L → L ≤ r →
      ∃ T : ℝ, 0 < T ∧ Later γ L K T := by
  obtain ⟨W,hW,h⟩ := wave_magnitude hg hk
  have hκ := e.reserve
  refine ⟨min 1 (min (ρ/(W+1)) (1/(2*κ+1))),by positivity,?_⟩
  intro L hL hr'
  simp only [le_min_iff] at hr'
  obtain ⟨h₁,h₂,h₃⟩ := hr'
  have hρ : (W+1)*L ≤ ρ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp h₂
  have hc : κ*(L+L) ≤ 1 := by
    linarith only [(le_div_iff₀ (by positivity)).mp h₃,hL]
  have hT : 0 < 2*M+8*(D*T) := by
    have hM := e.factor
    have hD := e.scale
    have hT := e.charge
    positivity
  exact ⟨_,hT,e.later hg (show WaveConstant γ W K from ⟨hW,h⟩) h₁ hρ hc⟩

theorem small_later (hg : 1 < γ) (hk : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ ∀ L : ℝ, 0 < L → L ≤ r → ∃ T : ℝ, 0 < T ∧ Later γ L K T := by
  obtain ⟨r,hr,hB⟩ := sharp_frame hg (hk.insert (equilibrium γ))
  obtain ⟨_,_,_,_,_,z⟩ := scale_exists hg (hk.insert (equilibrium γ)) hr hB
  obtain ⟨ρ,D,M,hρ,hr',⟨w⟩⟩ := coordinates hg hk z.positive
  exact (z.metric hg w hr').small_later hg hρ hk

end Glass.MixedGrid12
