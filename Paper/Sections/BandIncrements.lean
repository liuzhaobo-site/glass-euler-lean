import Paper.Sections.MixIncrement

/-! Uniform spatial L¹ continuity of the three families at fixed precision.
The constants may depend on the finite trial and its individual shapes. -/
open Set MeasureTheory
open scoped NNReal
namespace Glass
variable {ι κ ν : Type} {H : ℝ}

namespace TrialBand
variable {j : SpeedBand} {F : TrialBand ι j H}

structure SmoothLabels (F : TrialBand ι j H) : Prop where
  mass : ∀ l, ∃ C : ℝ≥0, LipschitzOnWith C (F.m l) (Icc 0 H)
  shape : ∀ l, ∃ C : ℝ≥0, LipschitzWith C (F.φ l)

theorem SmoothLabels.single (hf : F.SmoothLabels) (l : ι) :
    ∃ A M : ℝ, 0 ≤ A ∧ 0 ≤ M ∧ ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H,
      (∫ x, F.labelDensity t x l) ≤ M ∧
      (∫ x, |F.labelDensity s x l - F.labelDensity t x l|) ≤ A * dist s t := by
  obtain ⟨K,hK⟩ := hf.mass l
  obtain ⟨C,hC⟩ := hf.shape l
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (F.cont l)
  let M := max B 0
  let L : ℝ := max (K : ℝ) (F.A l : ℝ)
  have hM : 0 ≤ M := le_max_right _ _
  have hL : 0 ≤ L := K.coe_nonneg.trans (le_max_left _ _)
  refine ⟨L + M*(2*volume.real (tsupport (F.φ l))*C)*L,M,by positivity,hM,?_⟩
  intro s hs t ht
  have hm : F.m l t ≤ M := by
    rw [← Real.norm_of_nonneg (F.pos l t ht)]
    exact (hB t ht).trans (le_max_left _ _)
  refine ⟨(F.label_mass l).trans_le hm, F.density_increment l hC hs ht hm ?_ ?_⟩
  · rw [← Real.dist_eq]
    exact (hK.dist_le_mul s hs t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · rw [← Real.dist_eq]
    exact ((F.lip l).dist_le_mul s hs t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

end TrialBand

theorem bandsQ_increments [Fintype ι] [Fintype κ] [Fintype ν]
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    (ha : a.SmoothLabels) (hd : d.SmoothLabels) (hk : k.SmoothLabels) :
    ∃ A M : ℝ, 0 ≤ A ∧ 0 ≤ M ∧ ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H,
      (∀ i, (∫ x, bandsQ a d k t i x) ≤ M) ∧
      (∀ i, (∫ x, |bandsQ a d k s i x - bandsQ a d k t i x|) ≤ A * dist s t) := by
  have h (i : Labels ι κ ν) :
      ∃ A M : ℝ, 0 ≤ A ∧ 0 ≤ M ∧ ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H,
        (∫ x, bandsQ a d k t i x) ≤ M ∧
        (∫ x, |bandsQ a d k s i x - bandsQ a d k t i x|) ≤ A * dist s t := by
    rcases i with (l|i)|r
    · exact ha.single l
    · exact hd.single i
    · exact hk.single r
  choose A M hbound using h
  refine ⟨∑ i, A i, ∑ i, M i, Finset.sum_nonneg fun i _ => (hbound i).1,
    Finset.sum_nonneg fun i _ => (hbound i).2.1,?_⟩
  intro s hs t ht
  constructor
  · intro i
    exact ((hbound i).2.2 s hs t ht).1.trans
      (Finset.single_le_sum (f := M) (fun i _ => (hbound i).2.1) (Finset.mem_univ i))
  · intro i
    exact ((hbound i).2.2 s hs t ht).2.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := A) (fun i _ => (hbound i).1) (Finset.mem_univ i)) dist_nonneg)

end Glass
