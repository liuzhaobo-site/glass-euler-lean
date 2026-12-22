import Next.AcousticIntegrable

open Set MeasureTheory
namespace Glass

private theorem acoustic_step_norm {E : Type*} [NormedAddCommGroup E] (w : E) (a b z : ℝ) :
    ‖(if a ≤ z then w else 0) - (if b ≤ z then w else 0)‖ =
      (Ico (min a b) (max a b)).indicator (fun _ => ‖w‖) z := by
  simp only [indicator, mem_Ico, min_le_iff, lt_max_iff]
  simp only [← not_le]
  by_cases ha : a ≤ z <;> by_cases hb : b ≤ z <;> simp [ha, hb]

/-- Each translated front contributes at most the area of the rectangle
with width equal to its displacement and height equal to its jump norm. -/
theorem acoustic_shift {ι : Type*} [Fintype ι] (γ : ℝ) (x y : ι → ℝ) (f : ι → SliceFront) :
    (∫ z, ‖acousticSlice γ x f z - acousticSlice γ y f z‖ ∂dx 1) ≤
      ∑ i, ‖acousticPair (((f i).deltaState γ).1, ((f i).deltaState γ).2.1)‖ *
        |x i - y i| := by
  let w := fun i => acousticPair (((f i).deltaState γ).1, ((f i).deltaState γ).2.1)
  let r := fun i => (Ico (min (x i) (y i)) (max (x i) (y i))).indicator (fun _ => ‖w i‖)
  have hr (i) (_ : i ∈ Finset.univ) : Integrable (r i) :=
    (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp))
  have hi := ((acoustic_integrable γ x f).sub (acoustic_integrable γ y f)).norm
  have h (z : ℝ) : ‖acousticSlice γ x f z - acousticSlice γ y f z‖ ≤ ∑ i, r i z := by
    rw [acousticSlice_sum, acousticSlice_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    exact acoustic_step_norm (w i) (x i) (y i) z
  have hs := integrable_finsetSum Finset.univ hr
  refine (integral_mono hi hs.integrableOn h).trans ?_
  refine (setIntegral_le_integral hs (ae_of_all _ fun z => (norm_nonneg _).trans (h z))).trans ?_
  rw [integral_finsetSum _ hr]
  refine Finset.sum_le_sum fun i _ => le_of_eq ?_
  unfold r w
  rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico_of_le inf_le_sup,
    smul_eq_mul, mul_comm, max_sub_min_eq_abs']

end Glass
