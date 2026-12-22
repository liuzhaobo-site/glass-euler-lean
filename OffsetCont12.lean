import Train12
open Set MeasureTheory Real Metric Finset Filter
open scoped NNReal ContDiff
noncomputable section
namespace Glass.New12
variable {n : ℕ} {γ b : ℝ} {w z z' : Fin n → ℝ} {f : Profile}

def offsetBand (z z' : ℝ) := Ico (min (3-z) (3-z')) (max (3-z) (3-z'))

theorem offset_indicator (w z z' x : ℝ) (hw : 0 ≤ w) :
    |(if x-3 < -z then w else 0) - (if x-3 < -z' then w else 0)| =
      (offsetBand z z').indicator (fun _ => w) x := by
  unfold offsetBand
  by_cases h : z ≤ z'
  · rw [min_eq_right (by linarith),max_eq_left (by linarith)]
    by_cases h1 : x < 3-z'
    · have h2 : x < 3-z := by linarith
      simp [show x-3 < -z from by linarith, show x-3 < -z' from by linarith,
        show x ∉ Ico (3-z') (3-z) from fun hh => h1.not_ge hh.1]
    by_cases h2 : x < 3-z
    · simp [show x-3 < -z from by linarith, show ¬ x-3 < -z' from by linarith,
        show x ∈ Ico (3-z') (3-z) from ⟨le_of_not_gt h1,h2⟩,abs_of_nonneg hw]
    simp [show ¬ x-3 < -z from by linarith,show ¬ x-3 < -z' from by linarith,
      show x ∉ Ico (3-z') (3-z) from fun hh => h2 hh.2]
  rw [min_eq_left (by linarith),max_eq_right (by linarith)]
  by_cases h1 : x < 3-z
  · have h2 : x < 3-z' := by linarith
    simp [show x-3 < -z from by linarith,show x-3 < -z' from by linarith,
      show x ∉ Ico (3-z) (3-z') from fun hh => h1.not_ge hh.1]
  by_cases h2 : x < 3-z'
  · simp [show ¬ x-3 < -z from by linarith,show x-3 < -z' from by linarith,
      show x ∈ Ico (3-z) (3-z') from ⟨le_of_not_gt h1,h2⟩,abs_of_nonneg hw]
  simp [show ¬ x-3 < -z from by linarith,show ¬ x-3 < -z' from by linarith,
    show x ∉ Ico (3-z) (3-z') from fun hh => h2 hh.2]

theorem offset_bound {J : ℝ≥0} (hJ : LipschitzOnWith J (trainState γ) (Icc 0 (2*b)))
    (hw : ∀ i, 0 ≤ w i) (hb : 0 ≤ b) (hs : ∑ i,w i ≤ b) :
    l1 6 (fun x => train γ b w z f (x-3)) (fun x => train γ b w z' f (x-3)) ≤
      (J:ℝ)*∑ i,w i*|z i-z' i| := by
  let v (i : Fin n) := (offsetBand (z i) (z' i)).indicator (fun _ => w i)
  have hv (i : Fin n) : Integrable (v i) := by
    apply (integrable_indicator_iff measurableSet_Ico).mpr
    exact integrableOn_const (by simp [Real.volume_Ico])
  have hnn (i : Fin n) (x : ℝ) : 0 ≤ v i x := indicator_nonneg (fun _ _ => hw i) _
  have hx (z : Fin n → ℝ) (x : ℝ) : trainQ b w z x ∈ Icc 0 (2*b) := by
    unfold trainQ
    constructor
    · exact add_nonneg hb (sum_nonneg fun i _ => by split <;> simp [hw i])
    · have h : (∑ i, if x < -z i then w i else 0) ≤ ∑ i,w i :=
        sum_le_sum fun i _ => by split <;> simp [hw i]
      linarith
  have hpoint (x : ℝ) : ‖train γ b w z f (x-3) - train γ b w z' f (x-3)‖ ≤
      (J:ℝ)*∑ i,v i x := by
    unfold train
    split
    · simp [mul_nonneg J.coe_nonneg (sum_nonneg fun i _ => hnn i x)]
    split
    · refine (hJ.norm_sub_le (hx z _) (hx z' _)).trans (mul_le_mul_of_nonneg_left ?_ J.coe_nonneg)
      rw [Real.norm_eq_abs,trainQ,trainQ,add_sub_add_left_eq_sub,← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans_eq ?_
      exact sum_congr rfl fun i _ => offset_indicator _ _ _ _ (hw i)
    simp [mul_nonneg J.coe_nonneg (sum_nonneg fun i _ => hnn i x)]
  unfold l1
  have hI : Integrable (fun x => (J:ℝ)*∑ i,v i x) :=
    (integrable_finsetSum _ fun i _ => hv i).const_mul _
  have hM : AEStronglyMeasurable (fun x => ‖train γ b w z f (x-3)-train γ b w z' f (x-3)‖) (dx 6) := by
    have hm (z : Fin n → ℝ) : Measurable (fun x => trainState γ (trainQ b w z (x-3))) := by
      apply ((rowGas_smooth γ).continuous.comp (by fun_prop : Continuous (fun q : ℝ => (q,q,entropy γ (reference γ))))).measurable.comp
      exact measurable_const.add (Finset.measurable_fun_sum _ fun i _ => Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const measurable_const)
    have he : (fun x => train γ b w z f (x-3)-train γ b w z' f (x-3)) =
      (fun x => if x-3 ∈ Ioo (-3:ℝ) 0 then trainState γ (trainQ b w z (x-3))-trainState γ (trainQ b w z' (x-3)) else 0) := by
      funext x
      by_cases h : x-3 ∈ Ioo (-3:ℝ) 0
      · have hh : x-3 ∉ Ioo (0:ℝ) 1 := fun e => h.2.not_ge e.1.le
        simp [train,h,hh]
      simp [train,h]
    change AEStronglyMeasurable (norm ∘ (fun x => train γ b w z f (x-3)-train γ b w z' f (x-3))) (dx 6)
    rw [he]
    exact ((Measurable.ite ((measurable_id.sub_const 3) measurableSet_Ioo) ((hm z).sub (hm z')) measurable_const).norm).aestronglyMeasurable
  have hI' : Integrable (fun x => (J:ℝ)*∑ i,v i x) (dx 6) := hI.mono_measure Measure.restrict_le_self
  refine (integral_mono_ae (hI'.mono' hM (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hpoint x)) hI' (Eventually.of_forall hpoint)).trans ?_
  have hpos : ∀ x, 0 ≤ (J:ℝ)*∑ i,v i x := fun x => mul_nonneg J.coe_nonneg (sum_nonneg fun i _ => hnn i x)
  refine (setIntegral_le_integral hI (Eventually.of_forall hpos)).trans_eq ?_
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hv i)]
  congr 1
  apply sum_congr rfl
  intro i _
  change (∫ x, (offsetBand (z i) (z' i)).indicator (fun _ => w i) x) = _
  rw [offsetBand,integral_indicator measurableSet_Ico,setIntegral_const,Real.volume_real_Ico_of_le (min_le_max),smul_eq_mul]
  rcases le_total (z i) (z' i) with h|h
  · rw [min_eq_right (by linarith),max_eq_left (by linarith),abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  rw [min_eq_left (by linarith),max_eq_right (by linarith),abs_of_nonneg (sub_nonneg.mpr h)]
  ring
end Glass.New12

namespace Glass.New12
open Set MeasureTheory Real Metric
open scoped NNReal ContDiff

theorem train_offset_stability (γ : ℝ) :
    ∃ J : ℝ, 0 < J ∧ ∀ {n : ℕ} {b : ℝ} {w z z' : Fin n → ℝ} {f : Profile},
      0 ≤ b → b ≤ 1 → (∀ i, 0 ≤ w i) → (∑ i,w i ≤ b) →
      l1 6 (fun x => train γ b w z f (x-3)) (fun x => train γ b w z' f (x-3)) ≤
        J*∑ i,w i*|z i-z' i| := by
  have hd : ContDiff ℝ 1 (trainState γ) :=
    ((rowGas_smooth γ).comp
      (show ContDiff ℝ ∞ (fun q : ℝ => (q,q,entropy γ (reference γ))) by fun_prop)).of_le
      (by decide)
  obtain ⟨D,hD⟩ := hd.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := (0:ℝ)) (b := 2))
  refine ⟨(D:ℝ)+1,by positivity,?_⟩
  intro n b w z z' f hb hb' hw hs
  refine (offset_bound (f := f) (z := z) (z' := z')
    (hD.mono (Icc_subset_Icc_right (by linarith))) hw hb hs).trans ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (abs_nonneg _))
end Glass.New12

namespace Glass.New12
open scoped NNReal

theorem train_offset_norm (γ : ℝ) :
    ∃ J : ℝ, 0 < J ∧ ∀ {n : ℕ} {b : ℝ} {w z z' : Fin n → ℝ} {f : Profile},
      0 ≤ b → b ≤ 1 → (∀ i, 0 ≤ w i) → (∑ i,w i ≤ b) →
      l1 6 (fun x => train γ b w z f (x-3)) (fun x => train γ b w z' f (x-3)) ≤
        J*b*‖z-z'‖ := by
  obtain ⟨J,hJ,h⟩ := train_offset_stability γ
  refine ⟨J,hJ,?_⟩
  intro n b w z z' f hb hb' hw hs
  refine (h (f := f) (z := z) (z' := z') hb hb' hw hs).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hJ.le
  calc
    ∑ i,w i*|z i-z' i| ≤ ∑ i,w i*‖z-z'‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm (z-z') i
    _ = (∑ i,w i)*‖z-z'‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ b*‖z-z'‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
end Glass.New12

