import Next.AcousticShift
import Next.UniformAcoustic

open MeasureTheory
namespace Glass

/-- On a slab with fixed jumps, uniform front displacement controls the
acoustic L¹ increment. Neither separation nor cancellation is needed. -/
theorem acoustic_motion {γ : ℝ} (hg : 1 < γ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {ι : Type} [Fintype ι]
      (x y : ι → ℝ) (f : ι → SliceFront) {A V d : ℝ},
    0 ≤ A → 0 ≤ V → V ≤ 1 → 0 ≤ d →
    (∀ i, (f i).Small γ V) →
    (∑ i, (|(f i).left|+|(f i).right|)) ≤ A →
    (∑ i, (f i).extra) ≤ A →
    (∀ i, |x i - y i| ≤ d) →
    (∫ z, ‖acousticSlice γ x f z - acousticSlice γ y f z‖ ∂dx 1) ≤ D*A*d := by
  obtain ⟨C,hC,H⟩ := SliceFront.channels hg
  refine ⟨2*(C+3),by positivity,?_⟩
  intro ι _ x y f A V d hA hV hv hd hs htot haux hxy
  have hc : (∑ i, (f i).cost C V) ≤ (C+2)*A := by
    unfold SliceFront.cost
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left htot (mul_nonneg hC.le hV),
      mul_le_mul_of_nonneg_left hv (mul_nonneg hC.le hA),haux]
  have ha (a b c : ℝ) (h : |a-2*b| ≤ c) : |a| ≤ c + 2*|b| := by
    have he := (abs_sub_abs_le_abs_sub a (2*b)).trans h
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
    exact sub_le_iff_le_add.mp he
  let w := fun i => 2*(f i).cost C V + 2*(|(f i).left|+|(f i).right|)
  have hw (i) : ‖acousticPair (((f i).deltaState γ).1, ((f i).deltaState γ).2.1)‖ ≤ w i := by
    obtain ⟨hr,hl⟩ := H hV hv _ (hs i)
    refine (acoustic_pair_bound _ _).trans ?_
    unfold w
    linarith only [ha _ _ _ hr,ha _ _ _ hl]
  refine (acoustic_shift γ x y f).trans (le_trans (b := ∑ i, w i * d) ?_ ?_)
  · refine Finset.sum_le_sum fun i _ => ?_
    exact (mul_le_mul_of_nonneg_left (hxy i) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hw i) hd)
  · rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ hd
    unfold w
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    linarith only [hc,htot]

end Glass
