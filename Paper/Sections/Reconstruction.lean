import Paper.Sections.Compatibility
import Paper.Sections.Relative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! §7.2. Reconstruction on the whole line at fixed reverse time.
The two diagonal integrating factors have positive spatial means.
Rescaling each diagonal and translating the shear impose the prescribed
mean on the physical interval without imposing a boundary value. -/
noncomputable section
open Set MeasureTheory Real
open scoped Matrix.Norms.Operator
namespace Glass

attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {r t s h v w : ℝ → ℝ}

private theorem primitive_deriv (hr : Continuous r) (x : ℝ) :
    HasDerivAt (fun y => ∫ z in (0:ℝ)..y, r z) (r x) x :=
  intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable 0 x)
    hr.stronglyMeasurable.stronglyMeasurableAtFilter hr.continuousAt

theorem reconstruct_diagonal (hr : Continuous r) {a : ℝ} (ha : 0 < a) :
    ∃ h : ℝ → ℝ, (∀ x, 0 < h x) ∧ (∀ x, HasDerivAt h (h x * r x) x) ∧
      (∫ x in Ioo (0:ℝ) 1, h x) = a := by
  let H := fun x => exp (∫ y in (0:ℝ)..x, r y)
  have hd (x : ℝ) : HasDerivAt H (H x * r x) x := (primitive_deriv hr x).exp
  have hc : Continuous H := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  let c := ∫ x in Ioo (0:ℝ) 1, H x
  have hi : IntegrableOn H (Ioo 0 1) :=
    hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hp : 0 < c := by
    have hsup : Function.support H = univ := by
      ext x
      simp [Function.mem_support,H,Real.exp_ne_zero]
    unfold c
    rw [integral_pos_iff_support_of_nonneg (fun x => (exp_pos _).le) hi, hsup,
      Measure.restrict_apply_univ,Real.volume_Ioo]
    simp
  refine ⟨fun x => (a/c)*H x, fun x => mul_pos (div_pos ha hp) (exp_pos _),?_,?_⟩
  · intro x
    rw [mul_assoc]
    exact (hd x).const_mul (a/c)
  · rw [integral_const_mul]
    exact div_mul_cancel₀ a hp.ne'

theorem reconstruct_shear (hh : Continuous h) (ht : Continuous t) (u : ℝ) :
    ∃ v : ℝ → ℝ, (∀ x, HasDerivAt v (h x * t x) x) ∧
      (∫ x in Ioo (0:ℝ) 1, v x) = u := by
  let g := fun x => ∫ y in (0:ℝ)..x, h y*t y
  have hd (x : ℝ) : HasDerivAt g (h x*t x) x := primitive_deriv (hh.mul ht) x
  have hc : Continuous g := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have hi : IntegrableOn g (Ioo 0 1) :=
    hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  let d := u - ∫ x in Ioo (0:ℝ) 1, g x
  refine ⟨fun x => d+g x, fun x => (hd x).const_add d,?_⟩
  rw [integral_add (integrable_const _) hi,setIntegral_const,measureReal_def,Real.volume_Ioo]
  simp [d]

theorem triGroup_ode {x : ℝ} {a c b : ℝ}
    (hh : HasDerivAt h (h x*a) x) (hv : HasDerivAt v (h x*c) x)
    (hw : HasDerivAt w (w x*b) x) :
    HasDerivAt (fun y => triGroup (h y) (v y) (w y))
      (triGroup (h x) (v x) (w x) * triLie a c b) x := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [triGroup,triLie,Matrix.mul_apply,Fin.sum_univ_succ]
  all_goals first | exact hh | exact hv | exact hw | exact hasDerivAt_const _ _

theorem gasMatrix_integral_apply {Z : ℝ → GasMatrix} (hi : IntegrableOn Z (Ioo 0 1))
    (i j : Fin 3) :
    (∫ x in Ioo (0:ℝ) 1, Z x) i j = ∫ x in Ioo (0:ℝ) 1, Z x i j := by
  let ev : GasMatrix →L[ℝ] ℝ :=
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_id.matrix_elem i j }
  exact (ev.integral_comp_comm hi).symm

theorem triGroup_integral (hh : Continuous h) (hv : Continuous v) (hw : Continuous w) :
    (∫ x in Ioo (0:ℝ) 1, triGroup (h x) (v x) (w x)) =
      triGroup (∫ x in Ioo (0:ℝ) 1, h x) (∫ x in Ioo (0:ℝ) 1, v x)
        (∫ x in Ioo (0:ℝ) 1, w x) := by
  have hc : Continuous (fun y => triGroup (h y) (v y) (w y)) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [triGroup,hh,hv,hw,continuous_const]
  have hi : IntegrableOn (fun y => triGroup (h y) (v y) (w y)) (Ioo 0 1) :=
    (hc.continuousOn (s := Icc (0:ℝ) 1)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  ext i j
  rw [gasMatrix_integral_apply hi]
  fin_cases i <;> fin_cases j <;> simp [triGroup,measureReal_def,Real.volume_Ioo]

theorem reconstruct_exists (hr : Continuous r) (ht : Continuous t) (hs : Continuous s)
    {a u b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ h v w : ℝ → ℝ, (∀ x, 0 < h x ∧ 0 < w x) ∧
      (∀ x, HasDerivAt (fun y => triGroup (h y) (v y) (w y))
        (triGroup (h x) (v x) (w x) * triLie (r x) (t x) (s x)) x) ∧
      (∫ x in Ioo (0:ℝ) 1, triGroup (h x) (v x) (w x)) = triGroup a u b := by
  obtain ⟨h,hp,hd,hmean⟩ := reconstruct_diagonal hr ha
  obtain ⟨w,wp,wd,wmean⟩ := reconstruct_diagonal hs hb
  have hc : Continuous h := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  obtain ⟨v,vd,vmean⟩ := reconstruct_shear hc ht u
  refine ⟨h,v,w,fun x => ⟨hp x,wp x⟩,fun x => triGroup_ode (hd x) (vd x) (wd x),?_⟩
  have vc : Continuous v := continuous_iff_continuousAt.mpr (fun x => (vd x).continuousAt)
  have wc : Continuous w := continuous_iff_continuousAt.mpr (fun x => (wd x).continuousAt)
  rw [triGroup_integral hc vc wc,hmean,vmean,wmean]

theorem reconstruct_matrix (hr : Continuous r) (ht : Continuous t) (hs : Continuous s)
    {a u b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ Z : ℝ → GasMatrix, (∀ x, IsUnit (Z x)) ∧
      (∀ x, HasDerivAt Z (Z x * triLie (r x) (t x) (s x)) x) ∧
      (∫ x in Ioo (0:ℝ) 1, Z x) = triGroup a u b := by
  obtain ⟨h,v,w,hp,hd,hm⟩ := reconstruct_exists hr ht hs (u := u) ha hb
  refine ⟨fun x => triGroup (h x) (v x) (w x), ?_,hd,hm⟩
  intro x
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  exact Matrix.isUnit_det_of_right_inverse
    (triGroup_rightInverse (t := v x) (hp x).1.ne' (hp x).2.ne')

end Glass
