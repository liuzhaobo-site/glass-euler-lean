import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.OrderClosed

open Filter Set
namespace Glass.Tilt

/-- Glue two traces along a common endpoint with matching value and first derivative. -/
theorem join_line {f g : ℝ → ℝ} {a : ℝ}
    (hf : ∀ x ≤ a, ContDiffAt ℝ 1 f x) (hg : ∀ x ≥ a, ContDiffAt ℝ 1 g x)
    (hv : f a = g a) (hd : deriv f a = deriv g a) :
    ContDiff ℝ 1 (fun x => if x ≤ a then f x else g x) ∧
      ∀ x, deriv (fun x => if x ≤ a then f x else g x) x =
        if x ≤ a then deriv f x else deriv g x := by
  let u := fun x => if x ≤ a then f x else g x
  let d := fun x => if x ≤ a then deriv f x else deriv g x
  have hu (x : ℝ) : HasDerivAt u (d x) x := by
    unfold d
    rcases lt_trichotomy x a with hx | hx | hx
    · rw [if_pos hx.le]
      refine ((hf x hx.le).differentiableAt one_ne_zero).hasDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hx] with y hy using if_pos (mem_Iio.mp hy).le
    · subst x
      rw [if_pos le_rfl]
      have hl : HasDerivWithinAt u (deriv f a) (Iic a) a :=
        ((hf a le_rfl).differentiableAt one_ne_zero).hasDerivAt.hasDerivWithinAt.congr
          (fun _ hy => if_pos (mem_Iic.mp hy)) (if_pos le_rfl)
      have hr : HasDerivWithinAt u (deriv g a) (Ioi a) a :=
        ((hg a le_rfl).differentiableAt one_ne_zero).hasDerivAt.hasDerivWithinAt.congr
          (fun _ hy => if_neg (mem_Ioi.mp hy).not_ge) (by simp [u,hv])
      have h := hl.union (hr.congr_deriv hd.symm)
      rwa [Iic_union_Ioi, hasDerivWithinAt_univ] at h
    · rw [if_neg hx.not_ge]
      refine ((hg x hx.le).differentiableAt one_ne_zero).hasDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx] with y hy using if_neg (mem_Ioi.mp hy).not_ge
  have he : deriv u = d := funext fun x => (hu x).deriv
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun x => (hu x).differentiableAt, ?_⟩,
    fun x => (hu x).deriv⟩
  change Continuous (deriv u)
  rw [he]
  refine continuous_if_le (f := fun x : ℝ => x) (g := fun _ => a)
    (f' := deriv f) (g' := deriv g) continuous_id continuous_const ?_ ?_ ?_
  · exact fun x hx => ((hf x hx).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  · exact fun x hx => ((hg x hx).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  · intro x hx
    change x = a at hx
    exact hx.symm ▸ hd

end Glass.Tilt
