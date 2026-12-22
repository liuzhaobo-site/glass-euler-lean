import Paper.Sections.TrialConclusion

/-! §9.3. The total cost before moving allocations to their sources.
Absolute values are taken before integration over the line. -/
noncomputable section
open MeasureTheory Set
namespace Glass

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H V h B : ℝ}
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}

def rateTotal (P : ℝ → ℝ → CrossingBook ι κ ν) (t : ℝ) :=
  ∑ e, ∫ x, |(P t x).rate e|

theorem rateTotal_nonneg (P : ℝ → ℝ → CrossingBook ι κ ν) (t : ℝ) : 0 ≤ rateTotal P t :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _

theorem BookTrial.rate_slices (ht : BookTrial a d k P h B) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ e, Integrable (fun x => (P t x).rate e) :=
  ae_all_iff.mpr fun e => (ht.rate e).prod_right_ae

theorem BookTrial.rateTotal_integrable (ht : BookTrial a d k P h B) :
    IntegrableOn (rateTotal P) (Icc 0 H) :=
  integrable_finsetSum _ fun e _ => (ht.rate e).abs.integral_prod_left

theorem BookTrial.rateTotal_le (ht : BookTrial a d k P h B) (hh : 0 < h) (hB : 0 ≤ B) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), rateTotal P t ≤
      spendCoeff h B * (a.overlap d t + a.overlap k t + k.overlap d t) := by
  filter_upwards [ht.rate_slices,ht.rows,ae_restrict_mem measurableSet_Icc,
    (a.band_product_integrable d).prod_right_ae,
    (a.band_product_integrable k).prod_right_ae,
    (k.band_product_integrable d).prod_right_ae] with t hi hr hm iad iak ikd
  have he := integral_mono_ae
    (integrable_finsetSum Finset.univ fun e _ => (hi e).abs)
    (((iad.add iak).add ikd).const_mul (spendCoeff h B)) (by
      filter_upwards [hr] with x hx
      obtain ⟨_,_,_,_,hrow⟩ := hx
      exact hrow.costCell.cost hh hB (a.density_pos hm x) (d.density_pos hm x)
        (k.density_pos hm x))
  rw [integral_finsetSum _ (fun e _ => (hi e).abs),integral_const_mul,
    integral_add' (iad.add iak) ikd,integral_add' iad iak] at he
  exact he

theorem BookTrial.rate_integral (ht : BookTrial a d k P h B)
    (hb : TrialBand.BandBounds a d k V) (hh : 0 < h) (hB : 0 ≤ B) :
    (∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ e, Integrable (fun x => (P t x).rate e)) ∧
    IntegrableOn (rateTotal P) (Icc 0 H) ∧
    (∫ t in Icc 0 H, rateTotal P t) ≤ 24 * spendCoeff h B * V^2 := by
  refine ⟨ht.rate_slices,ht.rateTotal_integrable,?_⟩
  have iad := a.overlap_integrable d
  have iak := a.overlap_integrable k
  have ikd := k.overlap_integrable d
  have he := integral_mono_ae ht.rateTotal_integrable
    (((iad.add iak).add ikd).const_mul (spendCoeff h B)) (ht.rateTotal_le hh hB)
  rw [integral_const_mul,integral_add' (iad.add iak) ikd,integral_add' iad iak] at he
  have hs : 0 ≤ spendCoeff h B := by unfold spendCoeff; positivity
  exact he.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add hb.ad hb.ak) hb.kd)
    hs).trans_eq (by ring))

end Glass
