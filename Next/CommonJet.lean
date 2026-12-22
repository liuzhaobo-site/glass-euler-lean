import Next.EulerRows
import Next.InversePolynomial
import Next.TiltStrict
import Mathlib.Analysis.Calculus.TangentCone.Real

open Set
namespace Glass.Tilt

/-- The tangent derivative is the spatial derivative acted on by the
noncharacteristic matrix. Its inverse is a polynomial in the flux Jacobian. -/
private theorem jet_kernel {γ r : ℝ} {u : State} {A B : Plane →L[ℝ] State}
    (hg : 1 < γ) (hr : 0 < r) (hu : Physical γ u) (hc : 1 / EulerSound γ u < r)
    (ha : A (1,0) + fderiv ℝ (flux γ) u (A (0,1)) = 0)
    (hb : B (1,0) + fderiv ℝ (flux γ) u (B (0,1)) = 0)
    (hd : A (-r,1) = B (-r,1)) : A = B := by
  have hp := div_pos (mul_pos (zero_lt_one.trans hg) hu.2) hu.1
  have hgap : 1 < (γ*pressure γ u/u 0)*r^2 := by
    have hs : 0 < EulerSound γ u := Real.sqrt_pos.mpr hp
    have h : 1/r < EulerSound γ u := by
      rw [div_lt_iff₀ hr, mul_comm]
      exact (div_lt_iff₀ hs).mp hc
    have h' := one_lt_pow₀ ((div_lt_iff₀ hr).mp h) (by decide : (2:ℕ) ≠ 0)
    rwa [mul_pow,EulerSound,Real.sq_sqrt hp.le] at h'
  rw [show ((-r,1) : Plane) = (0,1) - r • ((1,0) : Plane) by ext <;> simp,
    map_sub, map_sub, map_smul, map_smul, eq_neg_of_add_eq_zero_left ha,
    eq_neg_of_add_eq_zero_left hb, smul_neg, smul_neg, sub_neg_eq_add, sub_neg_eq_add] at hd
  have hx : A (0,1) = B (0,1) := by
    have hi := inverse_polynomial (fderiv ℝ (flux γ) u) (flux_cube hu) hgap
    exact (hi (A (0,1))).symm.trans (by rw [hd]; exact hi (B (0,1)))
  have ht : A (1,0) = B (1,0) := by
    rw [eq_neg_of_add_eq_zero_left ha,eq_neg_of_add_eq_zero_left hb,hx]
  apply ContinuousLinearMap.ext
  intro v
  rw [show v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) by ext <;> simp,
    map_add,map_add,map_smul,map_smul,map_smul,map_smul,ht,hx]

/-- Euler solutions agreeing on a noncharacteristic segment have the same
ambient first derivative along the entire segment, including its endpoints. -/
theorem common_jet {γ r T a b : ℝ} {U W : Plane → State}
    (hab : a < b) (hr : 0 < r)
    (he : ∀ x ∈ Icc a b, U (T+r*(1-x),x) = W (T+r*(1-x),x))
    (hs : ∀ x ∈ Icc a b,
      SolvesAt γ U (x,T+r*(1-x)) ∧ SolvesAt γ W (x,T+r*(1-x)) ∧
      1 / EulerSound γ (U (T+r*(1-x),x)) < r)
    (hg : 1 < γ) :
    ∀ x ∈ Icc a b, fderiv ℝ U (T+r*(1-x),x) = fderiv ℝ W (T+r*(1-x),x) := by
  intro x hx
  obtain ⟨⟨hu,hp,hU⟩,⟨hw,_,hW⟩,hc⟩ := hs x hx
  let α : ℝ → Plane := fun y => (T+r*(1-y),y)
  have hα : HasDerivAt α (-r,1) x := by
    have h : HasDerivAt (fun y => T+r*(1-y)) (-r) x := by
      simpa using ((((hasDerivAt_id' x).const_sub 1).const_mul r).const_add T)
    exact h.prodMk (hasDerivAt_id' x)
  have hdU := (hu.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt (f := α) x hα
  have hdW := (hw.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt (f := α) x hα
  have hEq : EqOn (U ∘ α) (W ∘ α) (Icc a b) := fun _ hy => he _ hy
  have ht := UniqueDiffWithinAt.eq_deriv (Icc a b) (uniqueDiffOn_Icc hab x hx)
    hdU.hasDerivWithinAt (hdW.hasDerivWithinAt.congr (fun _ hy => hEq hy) (hEq hx))
  apply jet_kernel hg hr hp hc hU _ ht
  change fderiv ℝ W (α x) (1,0) + fderiv ℝ (flux γ) (U (α x)) (fderiv ℝ W (α x) (0,1)) = 0
  rw [show U (α x) = W (α x) from he x hx]
  exact hW

end Glass.Tilt
