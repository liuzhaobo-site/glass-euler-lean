import Paper.Sections.StationaryInput

/-! §8.2. Separate the two integrable parts of each stationary rate.
Only the drift needs a separate measurability hypothesis. -/
open Set MeasureTheory Filter
namespace Glass
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H h B : ℝ}
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}

theorem BookTrial.drift_split (ht : BookTrial a d k P h B) (hh : 0 < h) (hB : 0 ≤ B)
    (r : ν) (hw : AEStronglyMeasurable (fun z : ℝ × ℝ => (P z.1 z.2).driftK r)
      ((volume.restrict (Icc 0 H)).prod volume)) :
    Integrable (fun z : ℝ × ℝ => (P z.1 z.2).driftK r)
      ((volume.restrict (Icc 0 H)).prod volume) ∧
    Integrable (fun z : ℝ × ℝ => (P z.1 z.2).source r)
      ((volume.restrict (Icc 0 H)).prod volume) := by
  have hi : Integrable (fun z : ℝ × ℝ => (P z.1 z.2).driftK r)
      ((volume.restrict (Icc 0 H)).prod volume) := by
    apply integrable_of_iterated_bound hw
      (((k.band_product_integrable a).add (k.band_product_integrable d)).const_mul (36*B))
    filter_upwards [ht.rows,ae_restrict_mem measurableSet_Icc] with t hrow hm
    filter_upwards [hrow] with x hx
    obtain ⟨_,_,_,_,hr⟩ := hx
    apply (hr.driftK_bound hh hB (a.density_pos hm x)
      (d.density_pos hm x) (k.density_pos hm x) r).trans
    have hk : k.labelDensity t x r ≤ bandDensity k.X k.m k.φ t x :=
      Finset.single_le_sum (f := k.labelDensity t x) (fun i _ => k.density_pos hm x i)
        (Finset.mem_univ r)
    have ha : 0 ≤ ∑ l, a.labelDensity t x l := Finset.sum_nonneg fun l _ => a.density_pos hm x l
    have hd : 0 ≤ ∑ i, d.labelDensity t x i := Finset.sum_nonneg fun i _ => d.density_pos hm x i
    simp only [Pi.add_apply,← mul_add]
    rw [mul_assoc (36*B)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk (add_nonneg ha hd))
      (by positivity)
  refine ⟨hi,((ht.rate (lk r)).sub hi).congr ?_⟩
  exact Eventually.of_forall fun z => by
    simp only [Pi.sub_apply,CrossingBook.rate_stationary,add_sub_cancel_left]

end Glass
