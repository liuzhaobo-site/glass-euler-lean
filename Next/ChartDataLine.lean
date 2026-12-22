import Next.ChartEntropy
import Next.CompactSound
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Real
open scoped ContDiff
namespace Glass.Tilt

theorem chart_data {γ b : ℝ} {e : OpenPartialHomeomorph State State} {V : ℝ → State}
    (hg : 1 < γ) (he : ∀ x, e x = gammaFlux γ b x)
    (hr : ∀ y ∈ e.target, Physical γ (e.symm y) ∧ ContDiffAt ℝ 1 e.symm y)
    (hV : ContDiff ℝ ∞ V)
    (hv : ∀ x, V x ∈ e.target ∧ ContDiffAt ℝ ∞ (flux γ ∘ e.symm) (V x)) :
    ∃ q v S : ℝ → ℝ, ContDiff ℝ 1 q ∧ ContDiff ℝ 1 v ∧ ContDiff ℝ 2 S ∧
      ∀ x, gasState γ (q x) (v x) (S x) = e.symm (V x) ∧
        acousticC γ (q x) (S x) = EulerSound γ (e.symm (V x)) := by
  let W := fun x => e.symm (V x)
  have hp (x) : Physical γ (W x) := (hr (V x) (hv x).1).1
  have reg := fun x => chart_entropy hg he (hv x).1 (hp x) (hv x).2
  have hw : ContDiff ℝ ∞ W := contDiff_iff_contDiffAt.mpr
    (fun x => (reg x).1.comp x hV.contDiffAt)
  have hS : ContDiff ℝ ∞ (fun x => entropy γ (W x)) := contDiff_iff_contDiffAt.mpr
    (fun x => (reg x).2.comp x hV.contDiffAt)
  have hq : ContDiff ℝ ∞ (fun x => log (pressure γ (W x))) :=
    ((pressure_smooth γ).comp_contDiff hw hp).log (fun x => (hp x).2.ne')
  have h₁ : ContDiff ℝ ∞ (fun x => W x 1) :=
    (EuclideanSpace.proj 1 : State →L[ℝ] ℝ).contDiff.comp hw
  exact ⟨_,_,_,hq.of_le (by decide),h₁.of_le (by decide),hS.of_le (by decide),
    fun x => ⟨gasState_surj hg (hp x),(eulerSound_eq_acoustic hg (hp x)).symm⟩⟩

end Glass.Tilt

