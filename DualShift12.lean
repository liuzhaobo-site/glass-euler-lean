import Crop12
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue

/-! A spatial distributional variation budget controls the pairing
of each finite interior difference with a smooth unit test. -/
noncomputable section
open Set MeasureTheory Filter Glass.New12
open scoped ContDiff Topology
namespace Glass.EntropyLocal12

def SpatialBound (L T : ℝ) (f : Test) (J : ℝ) : Prop :=
  ∀ φ, IsTest L T φ → (∀ z, |φ z| ≤ 1) →
    |∫ z in strip L T, f z * fderiv ℝ φ z (0,1)| ≤ J

variable {L T J h s : ℝ} {f φ : Test}

private theorem shifted_derivative (hf : IntegrableOn f (strip L T))
    (hp : IsTest (L-h) T φ) (hb : ∀ z, |φ z| ≤ 1) (s : ℝ) :
    HasDerivAt (fun t => ∫ z in strip L T, f z * cropTest 0 t φ z)
      (-(∫ z in strip L T, f z * fderiv ℝ (cropTest 0 s φ) z (0,1))) s := by
  have hd : Continuous (fun z => fderiv ℝ φ z (0,1)) :=
    (hp.1.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨B,hB⟩ := (hp.2.1.fderiv_apply ℝ (0,1)).exists_bound_of_continuous hd
  have hc (t : ℝ) : Continuous (cropTest 0 t φ) := (crop_test hp 0 t).1.continuous
  have he (t : ℝ) (z : ℝ × ℝ) :
      fderiv ℝ (cropTest 0 t φ) z = fderiv ℝ φ (z + (-(0,t))) := by
    unfold cropTest
    rw [fderiv_comp_add_right]
  rw [← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t z => f z * cropTest 0 t φ z)
    (F' := fun t z => -(f z * fderiv ℝ (cropTest 0 t φ) z (0,1)))
    (bound := fun z => ‖f z‖ * B) (univ_mem : univ ∈ 𝓝 s)
    (Eventually.of_forall fun t => hf.aestronglyMeasurable.mul
      (hc t).aestronglyMeasurable)
    (hf.integrable.mul_bdd (hc s).aestronglyMeasurable (c := 1)
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb _))
    ?_ ?_ (hf.norm.mul_const B) ?_).2
  · have hds : Continuous (fun z => fderiv ℝ (cropTest 0 s φ) z (0,1)) :=
      ((crop_test hp 0 s).1.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hf.aestronglyMeasurable.mul hds.aestronglyMeasurable).neg
  · filter_upwards with z
    intro t _
    rw [norm_neg,norm_mul,he]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  · filter_upwards with z
    intro t _
    have hs : HasDerivAt (fun r : ℝ => z + (-(0,r))) (-(0,1) : ℝ × ℝ) t :=
      (((hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id' t)).neg).const_add z
    have hh := ((hp.1.differentiable (by simp) (z + (-(0,t)))).hasFDerivAt.comp_hasDerivAt t
      hs).const_mul (f z)
    rw [he]
    simpa only [Function.comp_def,map_neg,mul_neg,cropTest] using hh

private theorem shifted_pairing (hp : IsTest (L-h) T φ) (hs : s ∈ Icc 0 h) (f : Test) :
    (∫ z in strip L T, f z * cropTest 0 s φ z) =
      ∫ z in strip (L-h) T, f ((0,s)+z) * φ z := by
  have hsub : cropRect 0 s T (L-h) ⊆ strip L T :=
    Set.prod_mono (Ioo_subset_Ioo le_rfl (by simp))
      (Ioo_subset_Ioo hs.1 (by linarith only [hs.2]))
  have hz (z) (hz : z ∉ cropRect 0 s T (L-h)) : f z * cropTest 0 s φ z = 0 :=
    mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (mt (@(crop_test hp 0 s).2.2 z) hz))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z h => hz z (mt (@hsub z) h)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz,← crop_rect_integral]
  have he (z : ℝ × ℝ) : (0,s) + z + (-(0,s)) = z := by abel
  simp only [cropTest,he]

theorem shifted_integrable (hf : IntegrableOn f (strip L T)) (hs : s ∈ Icc 0 h) :
    IntegrableOn (fun z => f ((0,s)+z)) (strip (L-h) T) := by
  have hsub : cropRect 0 s T (L-h) ⊆ strip L T :=
    Set.prod_mono (Ioo_subset_Ioo le_rfl (by simp))
      (Ioo_subset_Ioo hs.1 (by linarith only [hs.2]))
  exact (crop_rect_preserving 0 s T (L-h)).integrable_comp_of_integrable (hf.mono_set hsub)

theorem spatial_pairing (hf : IntegrableOn f (strip L T)) (hb : SpatialBound L T f J)
    (hh : 0 ≤ h) (hp : IsTest (L-h) T φ) (hu : ∀ z, |φ z| ≤ 1) :
    (∫ z in strip (L-h) T, (f ((0,h)+z) - f z) * φ z) ≤ h*J := by
  have hn (s) (hs : s ∈ Ico 0 h) :
      ‖-(∫ z in strip L T, f z * fderiv ℝ (cropTest 0 s φ) z (0,1))‖ ≤ J := by
    obtain ⟨h₁,h₂,h₃⟩ := crop_test hp 0 s
    rw [norm_neg,Real.norm_eq_abs]
    exact hb _ ⟨h₁,h₂,h₃.trans (Set.prod_mono (Ioo_subset_Ioo le_rfl (by simp))
      (Ioo_subset_Ioo hs.1 (by linarith only [hs.2])))⟩ (fun _ => hu _)
  have hdiff := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ => (shifted_derivative hf hp hu s).hasDerivWithinAt) hn h (right_mem_Icc.mpr hh)
  rw [shifted_pairing hp (right_mem_Icc.mpr hh),shifted_pairing hp (left_mem_Icc.mpr hh),
    sub_zero,Real.norm_eq_abs,mul_comm J] at hdiff
  have hzero : ((0,0) : ℝ × ℝ) = 0 := rfl
  simp only [hzero,zero_add] at hdiff
  have hi (g : Test) (hg : IntegrableOn g (strip (L-h) T)) :
      IntegrableOn (fun z => g z * φ z) (strip (L-h) T) := by
    exact hg.integrable.mul_bdd hp.1.continuous.aestronglyMeasurable (c := 1)
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hu z)
  simp_rw [sub_mul]
  rw [integral_sub (hi _ (shifted_integrable hf (right_mem_Icc.mpr hh)))
    (hi _ (hf.mono_set (Set.prod_mono (Subset.refl _)
      (Ioo_subset_Ioo le_rfl (sub_le_self _ hh)))))]
  exact (le_abs_self _).trans hdiff

end Glass.EntropyLocal12
