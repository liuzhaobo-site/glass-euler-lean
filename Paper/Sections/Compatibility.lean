import Paper.Sections.LieDefs
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.NoncommRing

/-! §7.3. Compatibility of the right logarithmic space derivative with
the time evolution. The variables are ordered (reverse time s, space x).
All products below use the ordinary, noncommutative matrix product. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology ContDiff
namespace Glass

set_option backward.isDefEq.respectTransparency false

section Partial
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def matrixTime (Z : ℝ → ℝ → F) (s x : ℝ) := deriv (fun t => Z t x) s
def matrixSpace (Z : ℝ → ℝ → F) (s x : ℝ) := deriv (Z s) x
variable {Z : ℝ → ℝ → F} {s x : ℝ}

private theorem matrixTime_hasDeriv
    (h : DifferentiableAt ℝ (Function.uncurry Z) (s,x)) :
    HasDerivAt (fun t => Z t x) (fderiv ℝ (Function.uncurry Z) (s,x) (1,0)) s :=
  by
    have hd := h.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))
    exact hd

private theorem matrixSpace_hasDeriv
    (h : DifferentiableAt ℝ (Function.uncurry Z) (s,x)) :
    HasDerivAt (Z s) (fderiv ℝ (Function.uncurry Z) (s,x) (0,1)) x :=
  h.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x s).prodMk (hasDerivAt_id' x))

private theorem partialAlong {g : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (hg : HasDerivAt g v t) (w : ℝ × ℝ)
    {A : ℝ × ℝ → (ℝ × ℝ →L[ℝ] F)} (ha : DifferentiableAt ℝ A (g t)) :
    HasDerivAt (fun u => A (g u) w) (fderiv ℝ A (g t) v w) t := by
  have h := (ha.hasFDerivAt.comp_hasDerivAt t hg).clm_apply (hasDerivAt_const t w)
  simp only [map_zero,add_zero] at h
  exact h

set_option maxHeartbeats 450000 in
theorem matrix_mixed (hz : ContDiffAt ℝ 2 (Function.uncurry Z) (s,x)) :
    HasDerivAt (matrixTime Z s) (matrixTime (matrixSpace Z) s x) x := by
  let A := fderiv ℝ (Function.uncurry Z)
  have hd : DifferentiableAt ℝ A (s,x) :=
    (hz.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hx : HasDerivAt (matrixTime Z s) (fderiv ℝ A (s,x) (0,1) (1,0)) x := by
    apply (partialAlong ((hasDerivAt_const x s).prodMk (hasDerivAt_id' x)) (1,0)
      (A := A) hd).congr_of_eventuallyEq
    have ht : Tendsto (fun y => (s,y)) (𝓝 x) (𝓝 (s,x)) :=
      (continuous_const.prodMk continuous_id).tendsto _
    filter_upwards [ht.eventually (hz.eventually (by simp))] with y hy
    exact (matrixTime_hasDeriv (hy.differentiableAt (by norm_num))).deriv
  have hs : HasDerivAt (fun t => matrixSpace Z t x) (fderiv ℝ A (s,x) (1,0) (0,1)) s := by
    apply (partialAlong ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x)) (0,1)
      (A := A) hd).congr_of_eventuallyEq
    have ht : Tendsto (fun t => (t,x)) (𝓝 s) (𝓝 (s,x)) :=
      (continuous_id.prodMk continuous_const).tendsto _
    filter_upwards [ht.eventually (hz.eventually (by simp))] with t ht'
    exact (matrixSpace_hasDeriv (ht'.differentiableAt (by norm_num))).deriv
  rw [show matrixTime (matrixSpace Z) s x = deriv (fun t => matrixSpace Z t x) s from rfl,hs.deriv]
  convert! hx using 1
  exact (hz.isSymmSndFDerivAt (by simp)).eq _ _


/-- Differentiation of the spatial mean on the interior of a smooth time slab.
The derivative is bounded on the compact rectangle. -/
theorem matrix_mean_deriv [CompleteSpace F] {a b : ℝ} (hs : s ∈ Ioo a b)
    (hz : ∀ t ∈ Icc a b, ∀ x ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 (Function.uncurry Z) (t,x)) :
    IntegrableOn (matrixTime Z s) (Ioo 0 1) ∧
    HasDerivAt (fun t => ∫ x in Ioo (0:ℝ) 1, Z t x)
      (∫ x in Ioo (0:ℝ) 1, matrixTime Z s x) s := by
  have hz' (t : ℝ) (ht : t ∈ Icc a b) : ContinuousOn (Z t) (Icc (0:ℝ) 1) := by
    intro x hx
    exact ((hz t ht x hx).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun r => Z r x) (fderiv ℝ (Function.uncurry Z) (t,x) (1,0)) t :=
    matrixTime_hasDeriv ((hz t ht x hx).differentiableAt one_ne_zero)
  have hc : ContinuousOn (Function.uncurry (matrixTime Z)) (Icc a b ×ˢ Icc (0:ℝ) 1) := by
    have h : ContinuousOn (fun p => fderiv ℝ (Function.uncurry Z) p (1,0))
        (Icc a b ×ˢ Icc (0:ℝ) 1) :=
      fun y hy => (((hz _ hy.1 _ hy.2).continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const).continuousWithinAt
    exact h.congr (fun y hy => (hd _ hy.1 _ hy.2).deriv)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hs' := Ioo_subset_Icc_self hs
  have hm : ContinuousOn (matrixTime Z s) (Icc (0:ℝ) 1) :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hs',hx⟩)
  have hn : Icc a b ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := Z) (F' := matrixTime Z)
    (bound := fun _ => C) hn
  · filter_upwards [hn] with t ht
    exact ((hz' t ht).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  · exact (hz' s hs').integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · exact (hm.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact fun t ht => hC (t,x) ⟨ht,Ioo_subset_Icc_self hx⟩
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact fun t ht => (hd t ht x (Ioo_subset_Icc_self hx)).differentiableAt.hasDerivAt

end Partial

def compatError (Z Φ : ℝ → ℝ → GasMatrix) (s x : ℝ) :=
  (matrixTime Z s x + Z s x * Φ s x) * (Z s x)⁻¹

variable {Z R Φ : ℝ → ℝ → GasMatrix} {s x : ℝ}

private theorem matrix_inv_deriv {f : ℝ → GasMatrix} {B : GasMatrix}
    (hf : HasDerivAt f B x) (hu : IsUnit (f x)) :
    HasDerivAt (fun y => (f y)⁻¹) (-((f x)⁻¹ * B * (f x)⁻¹)) x := by
  have h := hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit
  rw [Matrix.coe_units_inv, IsUnit.unit_spec] at h
  have h' := h.comp_hasDerivAt x hf
  simpa only [Function.comp_def,neg_apply,
    ContinuousLinearMap.mulLeftRight_apply,Matrix.nonsing_inv_eq_ringInverse] using h'

theorem compat_local (hu : IsUnit (Z s x))
    (hspace : HasDerivAt (Z s) (Z s x * R s x) x)
    (hmix : HasDerivAt (matrixTime Z s)
      (matrixTime Z s x * R s x + Z s x * matrixTime R s x) x)
    (hp : DifferentiableAt ℝ (Φ s) x) :
    HasDerivAt (compatError Z Φ s) (Z s x *
      (matrixTime R s x + matrixSpace Φ s x + R s x * Φ s x - Φ s x * R s x) *
        (Z s x)⁻¹) x := by
  have h := matrix_inv_deriv hspace hu
  rw [← mul_assoc (Z s x)⁻¹ (Z s x), Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp hu),one_mul] at h
  convert! (hmix.add (hspace.mul hp.hasDerivAt)).mul h using 1
  simp only [Pi.add_apply,Pi.mul_apply,matrixSpace]
  noncomm_ring

theorem compat (hz : ContDiffAt ℝ 2 (Function.uncurry Z) (s,x))
    (hu : IsUnit (Z s x)) (hr : DifferentiableAt ℝ (fun t => R t x) s)
    (hp : DifferentiableAt ℝ (Φ s) x)
    (he : ∀ᶠ t in 𝓝 s, matrixSpace Z t x = Z t x * R t x) :
    HasDerivAt (compatError Z Φ s) (Z s x *
      (matrixTime R s x + matrixSpace Φ s x + R s x * Φ s x - Φ s x * R s x) *
        (Z s x)⁻¹) x := by
  have hd := hz.differentiableAt (by norm_num)
  have hx := (matrixSpace_hasDeriv hd).differentiableAt.hasDerivAt
  have hs := (matrixTime_hasDeriv hd).differentiableAt.hasDerivAt
  have ham : HasDerivAt (fun t => matrixSpace Z t x)
      (matrixTime Z s x * R s x + Z s x * matrixTime R s x) s :=
    (hs.mul hr.hasDerivAt).congr_of_eventuallyEq he
  have h₁ : HasDerivAt (Z s) (Z s x * R s x) x := by
    rw [← he.self_of_nhds]
    exact hx
  refine compat_local hu h₁ ?_ hp
  have h := matrix_mixed hz
  rw [show matrixTime (matrixSpace Z) s x = deriv (fun t => matrixSpace Z t x) s from rfl,ham.deriv] at h
  exact h


local instance gasMatrixOpTopology : TopologicalSpace GasMatrix :=
  (inferInstance : PseudoMetricSpace GasMatrix).toUniformSpace.toTopologicalSpace

/-- The zero-mean identity only uses the averaged relation and invertibility
almost everywhere. No pointwise time equation is imposed. -/
theorem compat_mean (hu : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), IsUnit (Z s x))
    (hz : IntegrableOn (matrixTime Z s) (Ioo 0 1))
    (hp : IntegrableOn (fun x => Z s x * Φ s x) (Ioo 0 1))
    (he : (∫ x in Ioo (0:ℝ) 1, matrixTime Z s x) =
      -(∫ x in Ioo (0:ℝ) 1, Z s x * Φ s x)) :
    (∫ x in Ioo (0:ℝ) 1, compatError Z Φ s x * Z s x) = 0 := by
  have heq : (fun x => compatError Z Φ s x * Z s x) =ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
      (fun x => matrixTime Z s x + Z s x * Φ s x) := by
    filter_upwards [hu] with x hx
    rw [compatError,mul_assoc,Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hx),mul_one]
  rw [integral_congr_ae heq,integral_add hz hp,he,neg_add_cancel]

theorem compat_mean_of_evolution {a b : ℝ} (hs : s ∈ Ioo a b)
    (hz : ∀ t ∈ Icc a b, ∀ x ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 (Function.uncurry Z) (t,x))
    (hu : ∀ x ∈ Ioo (0:ℝ) 1, IsUnit (Z s x))
    (hp : IntegrableOn (fun x => Z s x * Φ s x) (Ioo 0 1))
    (he : HasDerivAt (fun t => ∫ x in Ioo (0:ℝ) 1, Z t x)
      (-(∫ x in Ioo (0:ℝ) 1, Z s x * Φ s x)) s) :
    (∫ x in Ioo (0:ℝ) 1, compatError Z Φ s x * Z s x) = 0 := by
  obtain ⟨hi,hd⟩ := matrix_mean_deriv hs hz
  apply compat_mean _ hi hp (hd.unique he)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using hu x hx

end Glass
