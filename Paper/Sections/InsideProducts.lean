import Paper.Sections.LateCross
import Paper.Sections.InsideBirth

/-! §9.1. Sum the localized source against both acoustic densities. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace Glass
variable {H : ℝ} {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    (a : TrialBand ι .a H) (d : TrialBand κ .d H) (T : Finset ι)

theorem restricted_rows [DecidableEq ι] {A B t x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : t ∈ Icc 0 H) (f : ι → κ → ℝ) (p : ι → Prop)
    (h : ∀ l, p l → ∀ i, f l i ≤ A*(a.labelDensity t x l*d.labelDensity t x i) +
      B*((if l ∈ T then a.labelDensity t x l else 0)*d.labelDensity t x i)) :
    (∑ l, if p l then ∑ i, f l i else 0) ≤
      A*(bandDensity a.X a.m a.φ t x*bandDensity d.X d.m d.φ t x) +
      B*(bandDensity (a.subBand T).X (a.subBand T).m (a.subBand T).φ t x*
        bandDensity d.X d.m d.φ t x) := by
  have hT : bandDensity (a.subBand T).X (a.subBand T).m (a.subBand T).φ t x =
      ∑ l, if l ∈ T then a.labelDensity t x l else 0 := by
    rw [a.subBand_density,← Finset.sum_filter]
    simp
  rw [hT]
  change _ ≤ A*((∑ l, a.labelDensity t x l)*∑ i, d.labelDensity t x i) +
    B*((∑ l, if l ∈ T then a.labelDensity t x l else 0)*∑ i, d.labelDensity t x i)
  rw [Finset.sum_mul,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  split
  · rename_i hp
    exact Finset.sum_le_sum fun i _ => h l hp i
  · exact Finset.sum_nonneg fun i _ => by
      have ha := a.density_pos ht x l
      have hd := d.density_pos ht x i
      split <;> positivity

end Glass
