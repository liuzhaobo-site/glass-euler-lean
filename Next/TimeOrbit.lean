import Next.LabelError
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add

open Set Filter MeasureTheory
namespace Glass.Tilt

/-- At a fixed label, the characteristic and the carried value have the
prescribed time derivative throughout the interior of the time interval. -/
theorem time_orbit {X : Labels} {i : Bool} {h : ℝ} {w : ℝ → ℝ} {f : (ℝ × ℝ) → ℝ × ℝ}
    (hf : Continuous f) (hx : ∀ t ∈ Icc (-h) h, ∀ x,
      X i (t,x) = ((0,w x) : ℝ × ℝ) + ∫ s in (0:ℝ)..t, f (s,x))
    {t : ℝ} (ht : t ∈ Ioo (-h) h) (x : ℝ) :
    HasDerivAt (fun s => orbit X i s x) (f (t,x)) t := by
  have hc : Continuous (fun s => f (s,x)) :=
    hf.comp (continuous_id.prodMk continuous_const)
  have hd : HasDerivAt (fun u => ∫ s in (0:ℝ)..u, f (s,x)) (f (t,x)) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine (hd.const_add (x,w x)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  apply Prod.ext <;> simp [orbit, flowX, hx s hs x]

end Glass.Tilt
