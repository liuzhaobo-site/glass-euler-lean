import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Topology.Order.OrderClosed

open Set Filter
namespace Glass.Tilt

/-- Match first derivatives across the zero set of a continuous function.
The separating function need not be differentiable. -/
theorem join_half {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {u : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hu : Continuous u)
    (hv : ∀ x, u x = 0 → f x = g x)
    (hd : ∀ x, u x = 0 → fderiv ℝ f x = fderiv ℝ g x) :
    ContDiff ℝ 1 (fun x => if u x ≤ 0 then f x else g x) ∧
      ∀ x, fderiv ℝ (fun y => if u y ≤ 0 then f y else g y) x =
        if u x ≤ 0 then fderiv ℝ f x else fderiv ℝ g x := by
  let v := fun x => if u x ≤ 0 then f x else g x
  let D := fun x => if u x ≤ 0 then fderiv ℝ f x else fderiv ℝ g x
  let s := {x | u x ≤ 0}
  have hl : EqOn v f s := by
    intro y hy
    exact ite_eq_left (show u y ≤ 0 from hy)
  have hr : EqOn v g sᶜ := by
    intro y hy
    exact ite_eq_right (show ¬u y ≤ 0 from hy)
  have h (x : E) : HasFDerivAt v (D x) x := by
    have h₁ := (hf.differentiable one_ne_zero x).hasFDerivAt
    have h₂ := (hg.differentiable one_ne_zero x).hasFDerivAt
    unfold D
    rcases lt_trichotomy (u x) 0 with hx | hx | hx
    · rw [ite_eq_left hx.le]
      refine h₁.congr_of_eventuallyEq ?_
      filter_upwards [hu.continuousAt (Iio_mem_nhds hx)] with y hy
      exact hl (show u y ≤ 0 from (mem_Iio.mp hy).le)
    · rw [ite_eq_left hx.le]
      have he : v x = f x := hl hx.le
      have hleft := h₁.hasFDerivWithinAt.congr hl he
      have hright := h₂.hasFDerivWithinAt.congr hr (he.trans (hv x hx))
      have hboth := hleft.union (hright.congr_fderiv (hd x hx).symm)
      rwa [union_compl_self, hasFDerivWithinAt_univ] at hboth
    · rw [ite_eq_right hx.not_ge]
      refine h₂.congr_of_eventuallyEq ?_
      filter_upwards [hu.continuousAt (Ioi_mem_nhds hx)] with y hy
      exact hr (show ¬u y ≤ 0 from (mem_Ioi.mp hy).not_ge)
  have hc : Continuous D :=
    (hf.continuous_fderiv one_ne_zero).if_le (hg.continuous_fderiv one_ne_zero)
      hu continuous_const hd
  exact ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨D,hc,h⟩, fun x => (h x).fderiv⟩

end Glass.Tilt
