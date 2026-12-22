import Paper.Sections.AllocationTrial
import Paper.Sections.Refined

/-! §8.3. Total ordinary d births before the subsequent amplification.
The common launch weights sum to one. An AD row makes one extra copy
only for a designated crossing, while an AK row makes a single copy. -/
open Set MeasureTheory Filter
namespace Glass
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H h B V : ℝ}

theorem CrossingBook.Rules.birth_bound {P : CrossingBook ι κ ν}
    {a : ι → ℝ} {d : κ → ℝ} {k : ν → ℝ}
    {M : Labels ι κ ν → GasMatrix} {Tad : ι → κ → GasMatrix}
    {Tak : ι → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}
    (hr : P.Rules h B a d k M Tad Tak Tkd)
    (hh : 0 < h) (hB : 0 ≤ B) (ha : ∀ l, 0 ≤ a l) (hd : ∀ i, 0 ≤ d i)
    (hk : ∀ r, 0 ≤ k r) :
    (∑ i, P.birth i) ≤ 2*(2*B/h) * ((∑ l, a l) * ∑ i, d i) +
      (2*B/h) * ((∑ l, a l) * ∑ r, k r) := by
  unfold CrossingBook.birth
  rw [← Finset.sum_mul,hr.weight.2,one_mul]
  apply add_le_add
  · rw [Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← mul_assoc,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have he := ((hr.gainShare ha hd hk l).1 i).bound hh hB (ha l) (hd i)
    have hu := (le_abs_self _).trans he
    rcases hr.flag l i with hD|hD <;> rw [hD] <;> linarith only [hu,abs_nonneg (P.ad l i),he]
  · rw [Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← mul_assoc,Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => (le_abs_self _).trans
      (((hr.gainShare ha hd hk l).2 r).bound hh hB (ha l) (hk r))

variable {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}

theorem BookTrial.credit_nonneg (ht : BookTrial a d k P h B) (i : κ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), 0 ≤ credit P H i t := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,ht.rows] with t hmem hr
  rw [credit,indicator_of_mem hmem]
  apply integral_nonneg_of_ae
  filter_upwards [hr] with x hx
  obtain ⟨_,_,_,_,hrow⟩ := hx
  exact hrow.birth_nonneg (a.density_pos hmem x) (d.density_pos hmem x)
    (k.density_pos hmem x) i

theorem BookTrial.credit_integrable (ht : BookTrial a d k P h B) (i : κ) :
    IntegrableOn (credit P H i) (Icc 0 H) := by
  apply (ht.birth_integrable i).integral_prod_left.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t hmem
  rw [credit,indicator_of_mem hmem]

theorem BookTrial.birth_overlap (ht : BookTrial a d k P h B)
    (hh : 0 < h) (hB : 0 ≤ B) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), (∑ i, credit P H i t) ≤
      2*(2*B/h) * a.overlap d t + (2*B/h) * a.overlap k t := by
  have hi : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ i, Integrable (fun x => (P t x).birth i) :=
    ae_all_iff.mpr fun i => (ht.birth_integrable i).prod_right_ae
  filter_upwards [ht.rows,ae_restrict_mem measurableSet_Icc,hi,
    (a.band_product_integrable d).prod_right_ae,
    (a.band_product_integrable k).prod_right_ae] with t hrows hmem hint had hak
  have he (i) : credit P H i t = ∫ x, (P t x).birth i := by
    rw [credit,indicator_of_mem hmem]
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => hint i)]
  have hu := integral_mono_ae (integrable_finsetSum _ (fun i _ => hint i))
    ((had.const_mul (2*(2*B/h))).add (hak.const_mul (2*B/h))) (by
      filter_upwards [hrows] with x hx
      obtain ⟨_,_,_,_,hr⟩ := hx
      exact hr.birth_bound hh hB (a.density_pos hmem x) (d.density_pos hmem x)
        (k.density_pos hmem x))
  rw [integral_add' (had.const_mul _) (hak.const_mul _),integral_const_mul,integral_const_mul] at hu
  exact hu

theorem BookTrial.totalBirth (ht : BookTrial a d k P h B) (hs : TrialBand.BandBounds a d k V)
    (hH : 0 ≤ H) (hh : 0 < h) (hB : 0 ≤ B) :
    (∑ i, ∫ t in Icc 0 H, credit P H i t) ≤ 24*(2*B/h)*V^2 := by
  have hi (i : κ) := (ht.creditBalance hH i).birth
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  have had := (a.overlap_integrable d).const_mul (2*(2*B/h))
  have hak := (a.overlap_integrable k).const_mul (2*B/h)
  have hu := integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i))
    (had.add hak) (ht.birth_overlap hh hB)
  rw [integral_add' had hak,integral_const_mul,integral_const_mul] at hu
  exact (hu.trans (add_le_add (mul_le_mul_of_nonneg_left hs.ad (by positivity))
    (mul_le_mul_of_nonneg_left hs.ak (by positivity)))).trans_eq (by ring)

end Glass
