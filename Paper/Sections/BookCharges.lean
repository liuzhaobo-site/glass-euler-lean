import Paper.Sections.BookDebit
import Paper.Sections.BandIntegrable
import Paper.Sections.Refined

/-! §8.2. Sum over the paying labels before using the transverse
bound. Several stationary labels may charge the same payer. -/
open Set MeasureTheory Filter
open scoped Classical
namespace Glass
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H h B V : ℝ}

namespace CrossingBook

theorem sum_charge (P : CrossingBook ι κ ν) :
    (∑ l, P.charge l) = ∑ r, ∑ i, -P.kd r i := by
  unfold charge
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  simp

theorem Rules.charge_bound {P : CrossingBook ι κ ν} {a : ι → ℝ} {d : κ → ℝ} {k : ν → ℝ}
    {M : Labels ι κ ν → GasMatrix} {Tad : ι → κ → GasMatrix}
    {Tak : ι → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}
    (hr : P.Rules h B a d k M Tad Tak Tkd)
    (hh : 0 < h) (hB : 0 ≤ B) (hd : ∀ i, 0 ≤ d i) (hk : ∀ r, 0 ≤ k r) :
    (∑ l, P.charge l) ≤ 2*B/h * ((∑ r, k r) * ∑ i, d i) := by
  rw [sum_charge,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← mul_assoc,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (neg_le_abs _).trans ?_
  exact ((hr.kd r i).share (Or.inr rfl) (hk r) (hd i) rfl (Or.inl rfl)).bound
    hh hB (hk r) (hd i)

end CrossingBook

variable {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}

theorem BookTrial.charge_integrable (ht : BookTrial a d k P h B) (l : ι) :
    Integrable (fun z : ℝ × ℝ => (P z.1 z.2).charge l)
      ((volume.restrict (Icc 0 H)).prod volume) := by
  apply ((ht.gain l).sub (ht.rate (la l))).congr
  exact Eventually.of_forall fun z => by
    simp only [Pi.sub_apply,CrossingBook.rate_a,sub_sub_cancel]

theorem BookTrial.debit_integrable (ht : BookTrial a d k P h B) (l : ι) :
    IntegrableOn (debit P H l) (Icc 0 H) := by
  apply (ht.charge_integrable l).integral_prod_left.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t hmem
  rw [debit,indicator_of_mem hmem]

theorem BookTrial.charge_overlap (ht : BookTrial a d k P h B)
    (hh : 0 < h) (hB : 0 ≤ B) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), (∑ l, |debit P H l t|) ≤ 2*B/h * k.overlap d t := by
  have hi : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ l, Integrable (fun x => (P t x).charge l) :=
    ae_all_iff.mpr fun l => (ht.charge_integrable l).prod_right_ae
  filter_upwards [ht.rows,ae_restrict_mem measurableSet_Icc,hi,
    (k.band_product_integrable d).prod_right_ae] with t hrows hmem hint hprod
  have he (l) : |debit P H l t| = ∫ x, (P t x).charge l := by
    rw [debit,indicator_of_mem hmem]
    apply abs_of_nonneg
    apply integral_nonneg_of_ae
    filter_upwards [hrows] with x hx
    obtain ⟨_,_,_,_,hr⟩ := hx
    exact hr.charge_nonneg (d.density_pos hmem x) (k.density_pos hmem x) l
  simp_rw [he]
  rw [← integral_finsetSum _ (fun l _ => hint l),TrialBand.overlap,← integral_const_mul]
  apply integral_mono_ae (integrable_finsetSum _ (fun l _ => hint l)) (hprod.const_mul _)
  filter_upwards [hrows] with x hx
  obtain ⟨_,_,_,_,hr⟩ := hx
  exact hr.charge_bound hh hB (d.density_pos hmem x) (k.density_pos hmem x)

theorem BookTrial.totalCharges (ht : BookTrial a d k P h B) (hH : 0 ≤ H)
    (hh : 0 < h) (hB : 0 ≤ B) (hd : d.total H ≤ 2*V) :
    (∑ l, ∫ t in Icc 0 H, |debit P H l t|) ≤ 4*(2*B/h)*V*k.total H := by
  have hi (l : ι) : IntegrableOn (fun t => |debit P H l t|) (Icc 0 H) :=
    (ht.debit_integrable l).abs
  rw [← integral_finsetSum _ (fun l _ => hi l)]
  have hb := integral_mono_ae (integrable_finsetSum _ (fun l _ => hi l))
    ((k.overlap_integrable d).const_mul (2*B/h)) (ht.charge_overlap hh hB)
  rw [integral_const_mul] at hb
  exact (hb.trans (mul_le_mul_of_nonneg_left (k.cross_linear d (fun e => by cases e) hH hd)
    (by positivity))).trans_eq (by ring)

end Glass
