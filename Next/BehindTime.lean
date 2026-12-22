import Next.ConservedSpeed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.Prod

open Real Set Filter MeasureTheory Function
namespace Glass.Tilt

/-- On the common outgoing rectangle the endpoint pressure gap controls
the integral of the speed in conserved coordinates. -/
theorem behind_time {γ l k s t M D : ℝ} {q v : Plane → ℝ} {S : ℝ → ℝ}
    (hg : 1 < γ) (hl : l ≤ k) (hs : s ≤ t) (hM : 0 ≤ M)
    (h : ∀ u ∈ Icc s t, ∀ x ∈ Icc l k,
      SmoothAt γ q v S (x,u) ∧ ContDiffAt ℝ 1 v (u,x) ∧
      |deriv (fun y => v (u,y)) x| ≤ deriv (fun y => exp (q (u,y))) x ∧
      2+|v (u,x)|+exp (q (u,x)) ≤ M)
    (hd : ∀ u ∈ Icc s t, exp (q (u,k))-exp (q (u,l)) ≤ D) :
    (∫ x in Icc l k, ‖gasState γ (q (t,x)) (v (t,x)) (S x) -
      gasState γ (q (s,x)) (v (s,x)) (S x)‖) ≤ M*D*(t-s) := by
  let U := fun p : Plane => gasState γ (q p) (v p) (S p.2)
  let P := fun p : Plane => exp (q p)
  let F := fun u x : ℝ => fderiv ℝ P (u,x) (0,1)
  let G := fun u x : ℝ => M * F u x
  have hU (u) (hu : u ∈ Icc s t) (x) (hx : x ∈ Icc l k) :
      ContDiffAt ℝ 1 U (u,x) := by
    obtain ⟨ha,hv,_⟩ := h u hu x hx
    exact (ha.1.solves (p := (u,x)) hg ha.2.1 hv ha.2.2).1
  have hP (u) (hu : u ∈ Icc s t) (x) (hx : x ∈ Icc l k) :
      ContDiffAt ℝ 1 P (u,x) := (h u hu x hx).1.2.1.exp
  have hF (u) (hu : u ∈ Icc s t) (x) (hx : x ∈ Icc l k) :
      HasDerivAt (fun y => exp (q (u,y))) (F u x) x :=
    (hP u hu x hx).differentiableAt_one.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x u).prodMk (hasDerivAt_id' x))
  have hc : ContinuousOn (uncurry F) (Icc s t ×ˢ Icc l k) := by
    rintro ⟨u,x⟩ ⟨hu,hx⟩
    exact (((hP u hu x hx).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  have hc' : ContinuousOn (uncurry G) (Icc s t ×ˢ Icc l k) :=
    continuousOn_const.mul hc
  have hi : Integrable (uncurry G)
      ((volume.restrict (Icc s t)).prod (volume.restrict (Icc l k))) := by
    rw [Measure.prod_restrict,← IntegrableOn]
    exact hc'.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hspace (u) (hu : u ∈ Icc s t) : (∫ x in Icc l k, G u x) ≤ M * D := by
    have hc₁ : ContinuousOn (F u) (Icc l k) :=
      hc.comp (f := fun x => (u,x)) (continuousOn_const.prodMk continuousOn_id)
        (fun _ hx => ⟨hu,hx⟩)
    have hi₁ : IntervalIntegrable (F u) volume l k :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hl).mpr hc₁.integrableOn_Icc
    unfold G
    rw [integral_const_mul,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hl,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hF u hu x (by rwa [uIcc_of_le hl] at hx)) hi₁]
    exact mul_le_mul_of_nonneg_left (hd u hu) hM
  have htime (x) (hx : x ∈ Icc l k) :
      ‖U (t,x) - U (s,x)‖ ≤ ∫ u in Icc s t, G u x := by
    have hc₁ : ContinuousOn (fun u => G u x) (Icc s t) :=
      hc'.comp (f := fun u => (u,x)) (continuousOn_id.prodMk continuousOn_const)
        (fun _ hu => ⟨hu,hx⟩)
    have hu₁ : DifferentiableOn ℝ (fun u => U (u,x)) (Icc s t) := by
      intro u hu
      exact ((hU u hu x hx).differentiableAt_one.hasFDerivAt.comp_hasDerivAt u
        ((hasDerivAt_id' u).prodMk (hasDerivAt_const u x))).differentiableAt.differentiableWithinAt
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hs]
    refine norm_sub_le_integral_of_norm_deriv_le_of_le hs hu₁.continuousOn
      (hu₁.mono Ioo_subset_Icc_self) (Eventually.of_forall ?_)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr hc₁.integrableOn_Icc)
    intro u hu
    have hu' := Ioo_subset_Icc_self hu
    obtain ⟨ha,hv,hd',hb⟩ := h u hu' x hx
    unfold G
    rw [← (hF u hu' x hx).deriv]
    exact (conserved_speed hg ha hv hd').trans
      (mul_le_mul_of_nonneg_right hb ((abs_nonneg _).trans hd'))
  have hcont (u) (hu : u ∈ Icc s t) : ContinuousOn (fun x => U (u,x)) (Icc l k) := by
    intro x hx
    exact ((hU u hu x hx).continuousAt.comp (f := fun y => (u,y))
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  have hleft : IntegrableOn (fun x => ‖U (t,x) - U (s,x)‖) (Icc l k) :=
    ((hcont t (right_mem_Icc.mpr hs)).sub
      (hcont s (left_mem_Icc.mpr hs))).norm.integrableOn_Icc
  refine (setIntegral_mono_on hleft hi.integral_prod_right measurableSet_Icc htime).trans ?_
  change (∫ x in Icc l k, ∫ u in Icc s t, G u x) ≤ _
  rw [← integral_integral_swap hi]
  refine (setIntegral_mono_on hi.integral_prod_left (integrable_const (M*D))
    measurableSet_Icc hspace).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Icc_of_le hs,smul_eq_mul,mul_comm]

end Glass.Tilt
