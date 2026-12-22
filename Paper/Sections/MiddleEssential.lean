import Paper.Sections.MiddleStep

open Set MeasureTheory Filter
open scoped ENNReal
namespace Glass

theorem mid_essential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {N : ℕ} (hN : 2 ≤ N) (f : ℝ → E) :
    ENNReal.ofReal (∑ i ∈ Finset.Ico 1 N, ‖midDelta N i f‖) ≤
    ⨅ g : {g : ℝ → E // f =ᵐ[dx 1] g}, eVariationOn g.val (Ioo 0 1) := by
  apply le_iInf
  rintro ⟨g,hg⟩
  change _ ≤ eVariationOn g (Ioo 0 1)
  by_cases h : BoundedVariationOn g (Ioo 0 1)
  · have he (i : ℕ) (hi : i < N) : midMean N i f = midMean N i g := by
      unfold midMean
      rw [integral_congr_ae (ae_mono (Measure.restrict_mono (midCell_subset hN hi) le_rfl) hg)]
    have he' : ∑ i ∈ Finset.Ico 1 N, ‖midDelta N i f‖ =
        ∑ i ∈ Finset.Ico 1 N, ‖midDelta N i g‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨_,h'⟩ := Finset.mem_Ico.mp hi
      rw [midDelta,he i h',he (i-1) (by omega),midDelta]
    rw [he']
    exact (ENNReal.ofReal_le_ofReal (mid_variation hN h)).trans_eq (ENNReal.ofReal_toReal h)
  · unfold BoundedVariationOn at h
    rw [not_ne_iff.mp h]
    exact le_top

end Glass
