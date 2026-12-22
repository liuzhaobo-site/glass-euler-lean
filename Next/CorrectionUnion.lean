import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! §8.1. Stability of the correction integral on a moving union. The
intervals may overlap, be empty, or have their endpoints out of order. -/
noncomputable section
open MeasureTheory Set Filter
open scoped symmDiff ENNReal
namespace Glass.LeafTable

variable {ι : Type*} {f g : ℝ → ℝ} {K : ℝ}

def intervalUnion (a b : ι → ℝ) : Set ℝ := ⋃ i, Ioc (a i) (b i)

theorem measurableSet_intervalUnion [Countable ι] (a b : ι → ℝ) :
    MeasurableSet (intervalUnion a b) :=
  MeasurableSet.iUnion fun _ => measurableSet_Ioc

private theorem interval_shift (a b c d : ℝ) :
    Ioc a b ∆ Ioc c d ⊆ uIcc a c ∪ uIcc b d := by
  simp only [Set.subset_def, mem_symmDiff, mem_Ioc, mem_union, mem_uIcc]
  grind

private theorem moving_set_integral {A B D : Set ℝ} (ha : MeasurableSet A)
    (hb : MeasurableSet B) (hd : A ∆ B ⊆ D) (hμ : volume D < ∞)
    (hf : Integrable f) (hK : 0 ≤ K) (hbound : ∀ x, |f x| ≤ K) :
    |(∫ x in A, f x) - ∫ x in B, f x| ≤ K * volume.real D := by
  let F := fun x => A.indicator f x - B.indicator f x
  have h0 (x : ℝ) (hx : x ∉ D) : F x = 0 := by
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B
    · simp [F, hA, hB]
    · exact (hx (hd (mem_symmDiff.mpr (Or.inl ⟨hA, hB⟩)))).elim
    · exact (hx (hd (mem_symmDiff.mpr (Or.inr ⟨hB, hA⟩)))).elim
    · simp [F, hA, hB]
  rw [← integral_indicator ha, ← integral_indicator hb,
    ← integral_sub (hf.indicator ha) (hf.indicator hb), ← Real.norm_eq_abs]
  change ‖∫ x, F x‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  apply norm_setIntegral_le_of_norm_le_const hμ
  intro x _
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;>
    simp [F, hA, hB, Real.norm_eq_abs, hK, hbound x]

theorem intervalUnion_stable [Fintype ι] (hf : Integrable f) (hg : Integrable g)
    (hK : 0 ≤ K) (hb : ∀ x, |f x| ≤ K) (a b c d : ι → ℝ) :
    |(∫ x in intervalUnion a b, f x) - ∫ x in intervalUnion c d, g x| ≤
      (∫ x, |f x - g x|) + K * ∑ i, (|a i - c i| + |b i - d i|) := by
  let T := fun i => uIcc (a i) (c i) ∪ uIcc (b i) (d i)
  have hs : intervalUnion a b ∆ intervalUnion c d ⊆ ⋃ i, T i :=
    Set.iUnion_symmDiff_iUnion_subset.trans (Set.iUnion_mono fun i =>
      interval_shift (a i) (b i) (c i) (d i))
  have hc : IsCompact (⋃ i, T i) :=
    isCompact_iUnion (fun _ => isCompact_uIcc.union isCompact_uIcc)
  have hv : volume.real (⋃ i, T i) ≤ ∑ i, (|a i - c i| + |b i - d i|) := by
    refine (measureReal_iUnion_fintype_le T).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (measureReal_union_le _ _).trans_eq ?_
    rw [Real.volume_real_interval, Real.volume_real_interval,
      abs_sub_comm (c i), abs_sub_comm (d i)]
  have hmove := (moving_set_integral (measurableSet_intervalUnion a b)
    (measurableSet_intervalUnion c d) hs hc.measure_lt_top hf hK hb).trans
      (mul_le_mul_of_nonneg_left hv hK)
  have hδ : |(∫ x in intervalUnion c d, f x) - ∫ x in intervalUnion c d, g x| ≤
      ∫ x, |f x - g x| := by
    rw [← integral_sub hf.integrableOn hg.integrableOn, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      setIntegral_le_integral (s := intervalUnion c d) (hf.sub hg).norm
        (Eventually.of_forall fun _ => norm_nonneg _)
  exact (abs_sub_le _ (∫ x in intervalUnion c d, f x) _).trans
    ((add_le_add hmove hδ).trans_eq (add_comm _ _))

end Glass.LeafTable
