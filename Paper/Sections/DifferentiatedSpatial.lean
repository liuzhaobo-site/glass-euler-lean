import Paper.Sections.MeanZero

/-! Spatial differentiation after integrating the time derivative.
Only the chosen time is required to be regular. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false


variable {Z R : ℝ → ℝ → GasMatrix} {H t : ℝ}

def spatialProduct (Z R : ℝ → ℝ → GasMatrix) (s x : ℝ) := Z s x * R s x

theorem differentiated_spatial (ht : t ∈ Ioo 0 H)
    (hz : ∀ s ∈ Icc 0 H, ∀ x, HasDerivAt (Z s) (Z s x * R s x) x)
    (hr : ∀ s ∈ Icc 0 H, Continuous (R s))
    (hd : ∀ x, DifferentiableAt ℝ (fun s => R s x) t)
    (hc : Continuous (matrixTime R t))
    (h₀ : DifferentiableAt ℝ (fun s => Z s 0) t)
    (hi : IntegrableOn (matrixTime (spatialProduct Z R) t) (Ioo 0 1))
    (he : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => ∫ y in (0:ℝ)..x, spatialProduct Z R s y)
      (∫ y in (0:ℝ)..x, matrixTime (spatialProduct Z R) t y) t) :
    ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (matrixTime Z t)
      (matrixTime Z t x * R t x + Z t x * matrixTime R t x) x := by
  let f := matrixTime (spatialProduct Z R) t
  let g := fun x => matrixTime Z t 0 + ∫ y in (0:ℝ)..x, f y
  have hZ (s : ℝ) (hs : s ∈ Icc 0 H) : Continuous (Z s) :=
    continuous_iff_continuousAt.mpr fun x => (hz s hs x).continuousAt
  have hv (x) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (fun s => Z s x) (g x) t := by
    refine (h₀.hasDerivAt.add (he x hx)).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    have hh : Continuous (spatialProduct Z R s) := (hZ s hs).mul (hr s hs)
    change Z s x = Z s 0 + ∫ y in (0:ℝ)..x, Z s y * R s y
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hz s hs y)
      (hh.intervalIntegrable 0 x),add_sub_cancel]
  have hu := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hi
  have hg : ContinuousOn g (uIcc 0 1) := continuousOn_const.add
    (intervalIntegral.continuousOn_primitive_interval' hu left_mem_uIcc)
  rw [uIcc_of_le zero_le_one] at hg
  have hmem := Ioo_subset_Icc_self ht
  have hf : EqOn f (fun y => g y * R t y + Z t y * matrixTime R t y) (Ioo 0 1) :=
    fun y hy => ((hv y hy).mul (hd y).hasDerivAt).deriv
  have hcf : ContinuousOn f (Ioo 0 1) := ((hg.mono Ioo_subset_Icc_self).mul
    (hr t hmem).continuousOn |>.add ((hZ t hmem).mul hc).continuousOn).congr hf
  intro x hx
  have hn := Ioo_mem_nhds hx.1 hx.2
  have hix : IntervalIntegrable f volume 0 x := hu.mono_set (uIcc_subset_uIcc_left
    (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hx))
  have hh : HasDerivAt g (f x) x :=
    (intervalIntegral.integral_hasDerivAt_right hix
      ⟨_,hn,hi.aestronglyMeasurable⟩
      (hcf.continuousAt hn)).const_add _
  have heq : matrixTime Z t =ᶠ[𝓝 x] g :=
    Filter.eventuallyEq_of_mem hn fun y hy => (hv y hy).deriv
  have he' : f x = g x * R t x + Z t x * matrixTime R t x := hf hx
  rw [heq.self_of_nhds,← he']
  exact hh.congr_of_eventuallyEq heq

end Glass
