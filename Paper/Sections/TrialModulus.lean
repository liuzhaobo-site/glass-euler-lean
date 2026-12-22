import Paper.Sections.MeanDrift
import Paper.Defs.Euler

/-! §9. The total compatibility error is an additive defect in the
spatial L¹ modulus. There is no regularity hypothesis on time slices
of the residual and no loss from equivalence of matrix norms. -/
open MeasureTheory Set Function Filter
open scoped Matrix.Norms.Operator
namespace Glass
set_option backward.isDefEq.respectTransparency false

/-- Scalarize along a functional which norms the increment, then integrate
the variable upper bound over the open interval. -/
theorem ac_variable_drift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {A : ℝ → F} {B : ℝ → ℝ} {s t : ℝ}
    (hst : s ≤ t) (ha : AbsolutelyContinuousOnInterval A s t)
    (hi : IntegrableOn B (Ioo s t))
    (hd : ∀ᵐ u ∂volume.restrict (Ioo s t), ‖deriv A u‖ ≤ B u) :
    ‖A t - A s‖ ≤ ∫ u in Ioo s t, B u := by
  obtain ⟨g,hg,he⟩ := exists_dual_vector'' ℝ (A t - A s)
  change g (A t - A s) = ‖A t - A s‖ at he
  have h := g.lipschitzWith.comp_absolutelyContinuousOnInterval ha
  have hb : deriv (g ∘ A) ≤ᵐ[volume.restrict (Ioo s t)] B := by
    filter_upwards [hd,ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae ha.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with u hu hm hx
    rw [uIcc_of_le hst] at hx
    rw [(g.hasFDerivAt.comp_hasDerivAt u (hx (Ioo_subset_Icc_self hm)).hasDerivAt).deriv]
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact (g.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hg).trans hu)
  have hj := (intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mp h.intervalIntegrable_deriv
  have hl := integral_mono_ae hj hi hb
  rw [← integral_Ioc_eq_integral_Ioo (f := deriv (g ∘ A)), ← intervalIntegral.integral_of_le hst,
    h.integral_deriv_eq_sub, comp_apply, comp_apply, ← map_sub, he] at hl
  exact hl

attribute [local instance] gasMatrixOpTopology
variable {H D η : ℝ} {Z Φ : ℝ → ℝ → GasMatrix} {R E : ℝ → ℝ → ℝ}

/-- Only E needs to be nonnegative, since it is the only term estimated
by extension of the time interval. -/
theorem trial_modulus
    (ha : ∀ᵐ x ∂dx 1, AbsolutelyContinuousOnInterval (fun t => Z t x) 0 H)
    (hz : ∀ t ∈ Icc 0 H, Integrable (Z t) (dx 1))
    (hr : IntegrableOn (uncurry R) (strip 1 H))
    (he : IntegrableOn (uncurry E) (strip 1 H))
    (hn : ∀ᵐ p ∂volume.restrict (strip 1 H), 0 ≤ E p.1 p.2)
    (hd : ∀ᵐ p ∂volume.restrict (strip 1 H),
      ‖deriv (fun t => Z t p.2) p.1‖ ≤ R p.1 p.2 + E p.1 p.2)
    (hb : ∀ᵐ t ∂dx H, (∫ x, R t x ∂dx 1) ≤ D)
    (herr : (∫ p in strip 1 H, E p.1 p.2) ≤ η) :
    ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H,
      (∫ x, ‖Z t x - Z s x‖ ∂dx 1) ≤ D * |t-s| + η := by
  have : IsFiniteMeasure (dx 1) := by unfold dx; infer_instance
  have ordered (s t : ℝ) (hs : s ∈ Icc 0 H) (ht : t ∈ Icc 0 H) (hst : s ≤ t) :
      (∫ x, ‖Z t x - Z s x‖ ∂dx 1) ≤ D * (t-s) + η := by
    have sub : Ioo s t ⊆ Ioo 0 H := Ioo_subset_Ioo hs.1 ht.2
    have sub' : uIcc s t ⊆ uIcc 0 H := by
      rw [uIcc_of_le hst, uIcc_of_le (hs.1.trans hs.2)]
      exact Icc_subset_Icc hs.1 ht.2
    let U := Ioo s t ×ˢ Ioo (0:ℝ) 1
    have subU : U ⊆ strip 1 H := fun _ h => ⟨sub h.1,h.2⟩
    have prod : volume.restrict U = (volume.restrict (Ioo s t)).prod (dx 1) := by
      rw [Measure.volume_eq_prod, dx, Measure.prod_restrict]
    have ir : Integrable (uncurry R) ((volume.restrict (Ioo s t)).prod (dx 1)) := by
      rw [← prod]
      exact hr.mono_set subU
    have ie : Integrable (uncurry E) ((volume.restrict (Ioo s t)).prod (dx 1)) := by
      rw [← prod]
      exact he.mono_set subU
    have hd' := ae_restrict_of_ae_restrict_of_subset subU hd
    rw [prod] at hd'
    have hx := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hd')
    have irb : (∫ p in U, uncurry R p) ≤ D * (t-s) := by
      rw [prod, integral_prod _ ir]
      refine (integral_mono_ae ir.integral_prod_left (integrable_const D)
        (ae_restrict_of_ae_restrict_of_subset sub hb)).trans_eq ?_
      rw [setIntegral_const, Real.volume_real_Ioo_of_le hst, smul_eq_mul, mul_comm]
    have ieb : (∫ p in U, uncurry E p) ≤ η :=
      (setIntegral_mono_set he hn subU.eventuallySubset).trans herr
    refine le_trans ?_ (add_le_add irb ieb)
    rw [prod, ← integral_add ir ie,
      integral_prod_symm (fun p => uncurry R p + uncurry E p) (ir.add ie)]
    apply integral_mono_ae ((hz t ht).sub (hz s hs)).norm (ir.add ie).integral_prod_right
    filter_upwards [ha, hx, (ir.add ie).prod_left_ae] with x ha' hd'' hi
    exact ac_variable_drift hst (ha'.mono sub') hi hd''
  intro s hs t ht
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact ordered s t hs ht h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    simpa only [norm_sub_rev (Z s _) (Z t _)] using ordered t s ht hs h

/-- Application to the actual logarithmic compatibility error, with the
matrix products kept in the order dictated by its definition. -/
theorem trial_modulus_compat
    (ha : ∀ᵐ x ∂dx 1, AbsolutelyContinuousOnInterval (fun t => Z t x) 0 H)
    (hz : ∀ t ∈ Icc 0 H, Integrable (Z t) (dx 1))
    (hu : ∀ᵐ p ∂volume.restrict (strip 1 H), IsUnit (Z p.1 p.2))
    (hr : IntegrableOn (fun p : ℝ × ℝ => ‖Z p.1 p.2 * Φ p.1 p.2‖) (strip 1 H))
    (he : IntegrableOn (fun p : ℝ × ℝ => ‖compatError Z Φ p.1 p.2 * Z p.1 p.2‖)
      (strip 1 H))
    (hb : ∀ᵐ t ∂dx H, (∫ x, ‖Z t x * Φ t x‖ ∂dx 1) ≤ D)
    (herr : (∫ p in strip 1 H, ‖compatError Z Φ p.1 p.2 * Z p.1 p.2‖) ≤ η) :
    ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H,
      (∫ x, ‖Z t x - Z s x‖ ∂dx 1) ≤ D * |t-s| + η := by
  refine trial_modulus (R := fun t x => ‖Z t x * Φ t x‖)
    (E := fun t x => ‖compatError Z Φ t x * Z t x‖)
    ha hz hr he (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb herr
  filter_upwards [hu] with p hp
  rw [compatError, mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hp),
    mul_one, add_comm (‖Z p.1 p.2 * Φ p.1 p.2‖)]
  simpa only [add_sub_cancel_right, matrixTime] using
    norm_sub_le (matrixTime Z p.1 p.2 + Z p.1 p.2 * Φ p.1 p.2) (Z p.1 p.2 * Φ p.1 p.2)

end Glass

