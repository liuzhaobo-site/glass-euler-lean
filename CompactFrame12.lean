import Tilted12
import PureSpeed12

/-! One compact-set threshold simultaneously controls the acoustic
secant, signed velocity coefficient and the speed of every connector. -/
noncomputable section
open Set Real Filter Metric
namespace Glass.MixedGrid12
open Interaction12

section Estimates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {f : E → ℝ}

theorem eventually_lip (hK : IsCompact K) (hf : ContDiff ℝ 2 f) :
    ∀ᶠ C : ℝ in atTop, ∀ x ∈ K, ∀ y ∈ K, |f y-f x| ≤ C*‖y-x‖ := by
  have h : ContDiff ℝ 1 f := hf.of_le (by decide)
  obtain ⟨A,hA⟩ := h.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  filter_upwards [eventually_ge_atTop (A:ℝ)] with C hC x hx y hy
  rw [← Real.norm_eq_abs]
  exact (hA.norm_sub_le hy hx).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

theorem eventually_bounded (hK : IsCompact K) (hf : Continuous f) :
    ∀ᶠ C : ℝ in atTop, ∀ x ∈ K, |f x| ≤ C := by
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  filter_upwards [eventually_ge_atTop A] with C hC x hx
  rw [← Real.norm_eq_abs]
  exact (hA x hx).trans hC

theorem eventually_away (hK : IsCompact K) (hf : Continuous f) (hp : ∀ x, 0 < f x) :
    ∀ᶠ C : ℝ in atTop, ∀ x ∈ K, 1 ≤ C*f x := by
  filter_upwards [eventually_bounded hK (hf.inv₀ fun x => (hp x).ne')] with C h x hx
  rw [← div_le_iff₀ (hp x),one_div]
  exact (le_abs_self _).trans (h x hx)

end Estimates

def box (K : Set Triple) := K ×ˢ closedBall (0:Triple) 1
def spanBox (K : Set Triple) := K ×ˢ (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1)

theorem box_mem {K : Set Triple} {p q : Triple} (hp : p ∈ K) (hq : ‖q‖ ≤ 1) :
    (p,q) ∈ box K := ⟨hp,by simpa using hq⟩

structure CompactFrame (γ C : ℝ) (K : Set Triple) : Prop where
  scale : 2 ≤ C
  coeff : ∀ i, ∀ z ∈ box K, |velCoeff γ z.1 z.2 i| ≤ C
  speed : ∀ i, ∀ z ∈ box K, |fanSpeed γ z.1 z.2 i| ≤ C
  coeff_away : ∀ i, i ≠ 1 → ∀ z ∈ box K, 1 ≤ C*velCoeff γ z.1 z.2 i
  slope : ∀ i, ∀ z ∈ spanBox K, |pureCoeff γ i z.1 z.2.1 z.2.2| ≤ C
  slope_away : ∀ i, ∀ z ∈ spanBox K, 1 ≤ C*pureCoeff γ i z.1 z.2.1 z.2.2
  sound : ∀ p ∈ K, 1 ≤ C*acousticC γ p.1 p.2.2
  coeff_lip : ∀ i, ∀ u ∈ box K, ∀ v ∈ box K,
    |velCoeff γ v.1 v.2 i-velCoeff γ u.1 u.2 i| ≤ C*‖v-u‖
  speed_lip : ∀ i, ∀ u ∈ box K, ∀ v ∈ box K,
    |fanSpeed γ v.1 v.2 i-fanSpeed γ u.1 u.2 i| ≤ C*‖v-u‖
  tilt : ∀ p p' q q' i α s δ,
      ((FrontAccuracy γ δ K p i α s ∧ p' = spaceWave γ i α p ∧
        signedFan γ p' q' = signedFan γ p q) ∨
       (FrontAccuracy γ δ K (signedFan γ p q) i α s ∧ p' = p ∧
        signedFan γ p' q' = spaceWave γ i α (signedFan γ p q))) →
      0 ≤ δ → |∑ j, (piece γ s p' q' j-piece γ s p q j)| ≤ C* |α| *δ
  fronts : ∀ i p, p ∈ K → ∀ α, |α| ≤ 1 → ‖spaceWave γ i α p-p‖ ≤ C* |α|

theorem compact_frame {γ : ℝ} (hg : 1 < γ) {K : Set Triple} (hK : IsCompact K) :
    ∀ᶠ C : ℝ in atTop, CompactFrame γ C K := by
  have hB : IsCompact (box K) := hK.prod (isCompact_closedBall _ _)
  have hS : IsCompact (spanBox K) := hK.prod (isCompact_Icc.prod isCompact_Icc)
  have h₁ := eventually_all.mpr (fun i => eventually_bounded hB (velCoeff_reg hg i).continuous)
  have h₂ := eventually_all.mpr (fun i => eventually_bounded hB (fanSpeed_reg hg i).continuous)
  have h₃ : ∀ᶠ C : ℝ in atTop, ∀ i : Fin 3, i ≠ 1 → ∀ z ∈ box K, 1 ≤ C*velCoeff γ z.1 z.2 i := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : i = 1
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    filter_upwards [eventually_away hB (velCoeff_reg hg i).continuous
      (fun z => velCoeff_pos hg z.1 z.2 h)] with C hC
    exact fun _ => hC
  have h₄ := eventually_all.mpr (fun i => eventually_bounded hS (pureCoeff_cont hg i))
  have h₅ := eventually_all.mpr (fun i => eventually_away hS (pureCoeff_cont hg i)
    (fun z => pureCoeff_pos hg i z.1 z.2.1 z.2.2))
  have h₆ := eventually_away (f := fun p : Triple => acousticC γ p.1 p.2.2)
    hK (by unfold acousticC cOut; fun_prop) (fun p => acousticC_pos hg _ _)
  have h₇ := eventually_all.mpr (fun i => eventually_lip hB (velCoeff_reg hg i))
  have h₈ := eventually_all.mpr (fun i => eventually_lip hB (fanSpeed_reg hg i))
  obtain ⟨A,_,h₉⟩ := tilt_cross hg hK
  obtain ⟨B,_,h₁₀⟩ := wave_magnitude hg hK
  filter_upwards [eventually_ge_atTop (2:ℝ),h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,
      eventually_ge_atTop A,eventually_ge_atTop B]
    with C hC h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ hA hB'
  refine ⟨hC,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,?_,?_⟩
  · intro p p' q q' i α s δ h hd
    refine (h₉ _ _ _ _ _ _ _ _ h).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (abs_nonneg _)) hd
  intro i p hp α hα
  exact (h₁₀ i p hp α hα).trans (mul_le_mul_of_nonneg_right hB' (abs_nonneg _))

end Glass.MixedGrid12

