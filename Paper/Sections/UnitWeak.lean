import Paper.Sections.UnitPairs
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Changing time variables in the weak formulation, §4. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology
namespace Glass
variable {γ L T a b r : ℝ} {φ : Test} {U : Path}

def unitPath (a b z : ℝ) (U : Path) : Path :=
  fun t x => unitMap a b z (U (t/unitTime a b) x)

def scaleT (r : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (r • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem scaleT_apply (r : ℝ) (y : ℝ × ℝ) : scaleT r y = (r*y.1,y.2) := rfl

private def scaleHomeo (hr : 0 < r) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  (Homeomorph.smul (Units.mk0 r hr.ne')).prodCongr (Homeomorph.refl ℝ)

theorem scaleT_preimage (hr : 0 < r) (L T : ℝ) :
    scaleT r ⁻¹' strip L (r*T) = strip L T := by
  ext y
  change (r*y.1 ∈ Ioo 0 (r*T) ∧ y.2 ∈ Ioo 0 L) ↔ (y.1 ∈ Ioo 0 T ∧ y.2 ∈ Ioo 0 L)
  simp only [mem_Ioo, mul_pos_iff_of_pos_left hr, mul_lt_mul_iff_right₀ hr]

theorem scaleT_test (hr : 0 < r) (hφ : IsTest L (r*T) φ) :
    IsTest L T (φ ∘ scaleT r) := by
  refine ⟨hφ.1.comp (scaleT r).contDiff, hφ.2.1.comp_homeomorph (scaleHomeo hr), ?_⟩
  rw [← scaleT_preimage hr L T]
  exact (tsupport_comp_subset_preimage φ (scaleT r).continuous).trans
    (preimage_mono hφ.2.2)

theorem scaleT_volume (hr : 0 < r) :
    Measure.map (scaleT r) volume = ENNReal.ofReal r⁻¹ • volume := by
  rw [Measure.volume_eq_prod]
  change Measure.map (Prod.map (fun x : ℝ => r • x) (id : ℝ → ℝ))
    ((volume : Measure ℝ).prod volume) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id,
    Measure.map_addHaar_smul _ hr.ne', Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hr),
    Measure.map_id, Measure.prod_smul_left]

theorem scaleT_integral (hr : 0 < r) (L T : ℝ) (f : ℝ × ℝ → ℝ) :
    (∫ y in strip L (r*T), f y) = r * ∫ x in strip L T, f (scaleT r x) := by
  have he : (∫ y in strip L (r*T), f y ∂Measure.map (scaleT r) volume) =
      ∫ x in scaleT r ⁻¹' strip L (r*T), f (scaleT r x) :=
    setIntegral_map_equiv (scaleHomeo hr).toMeasurableEquiv f _
  rw [scaleT_preimage hr, scaleT_volume hr, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr hr).le, smul_eq_mul] at he
  rw [← he, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

theorem unit_weak (ha : 0 < a) (hb : 0 < b) (z : ℝ) (U : Path) (E Q : State → ℝ)
    (hφ : IsTest L (unitTime a b*T) φ) :
    weak L (unitTime a b*T) (unitPath a b z U) E Q φ =
      weak L T U (E ∘ unitMap a b z) (unitTime a b • (Q ∘ unitMap a b z))
        (φ ∘ scaleT (unitTime a b)) := by
  have hr : 0 < unitTime a b := Real.sqrt_pos.2 (div_pos ha hb)
  unfold weak
  rw [scaleT_integral hr, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have hd := ((hφ.1.differentiable (by simp) _).hasFDerivAt.comp y
    (scaleT (unitTime a b)).hasFDerivAt).fderiv
  have ht : scaleT (unitTime a b) (1,0) = unitTime a b • (1,0) := by
    rw [scaleT_apply]; simp
  have hx : scaleT (unitTime a b) (0,1) = (0,1) := by rw [scaleT_apply]; simp
  rw [hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ht, hx, map_smul]
  simp only [unitPath, scaleT_apply, mul_div_cancel_left₀ _ hr.ne', Function.comp_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem unit_inequality (hγ : 1 < γ) (ha : 0 < a) (hb : 0 < b) (z : ℝ)
    (hU : Admissible γ L T U) {E Q : State → ℝ} (h : EntropyPair γ E Q)
    (hφ : IsTest L (unitTime a b*T) φ) (hp : ∀ y, 0 ≤ φ y) :
    0 ≤ weak L (unitTime a b*T) (unitPath a b z U) E Q φ := by
  rw [unit_weak ha hb z U E Q hφ]
  exact hU.2.2.2 _ _ (unit_entropy_pair hγ ha hb z h) _
    (scaleT_test (Real.sqrt_pos.2 (div_pos ha hb)) hφ) (fun _ => hp _)


private def Vanishes (L T : ℝ) (f : Test) :=
  IntegrableOn f (strip L T) ∧ (∫ y in strip L T, f y) = 0

private theorem Vanishes.add {f g : Test} (hf : Vanishes L T f) (hg : Vanishes L T g) :
    Vanishes L T (fun y => f y + g y) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2, add_zero]⟩

private theorem Vanishes.mul {f : Test} (hf : Vanishes L T f) (c : ℝ) :
    Vanishes L T (fun y => c * f y) :=
  ⟨hf.1.const_mul _, by rw [integral_const_mul, hf.2, mul_zero]⟩

private theorem test_dir (hφ : IsTest L T φ) (w : ℝ × ℝ) :
    Vanishes L T (fun y => fderiv ℝ φ y w) := by
  have hf : Integrable (fun y => fderiv ℝ φ y w) volume :=
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hφ.2.1.fderiv_apply ℝ w)
  refine ⟨hf.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
    rw [fderiv_of_notMem_tsupport ℝ (mt (@hφ.2.2 y) hy), zero_apply])]
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => (1 : ℝ)) (g := φ) (v := w)
    (by simp) (by simpa using hf)
    (by simpa using hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1)
    (fun _ _ => differentiableAt_const _) (fun x _ => hφ.1.differentiable (by simp) x)
  simpa using hi

private theorem test_weight (hU : Admissible γ L T U) (hφ : IsTest L T φ) (w : ℝ × ℝ)
    {f : State → ℝ} (hm : Measurable f) (hc : ContinuousOn f {u | Physical γ u}) :
    IntegrableOn (fun y => f (U y.1 y.2) * fderiv ℝ φ y w) (strip L T) := by
  have hh := (hm.comp_aemeasurable hU.1.aemeasurable).aestronglyMeasurable
  obtain ⟨K,hK,hs,hv⟩ := hU.2.1
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn (hc.mono hs)
  have hprod : volume.restrict (strip L T) =
      (volume.restrict (Ioo 0 T)).prod (dx L) := by
    rw [Measure.volume_eq_prod, strip, dx, ← Measure.prod_restrict]
  have : SFinite (dx L) := by unfold dx; infer_instance
  rw [hprod] at hh
  have hb : ∀ᵐ y ∂(volume.restrict (Ioo 0 T)).prod (dx L), ‖hh.mk _ y‖ ≤ A := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_le hh.stronglyMeasurable_mk.measurable.norm measurable_const)).mpr
    have he := hh.ae_eq_mk
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := T)),
      Measure.ae_ae_of_ae_prod he] with t htv he'
    filter_upwards [he', hv t (Ioo_subset_Icc_self htv)] with x hx hx'
    rw [← hx]
    exact hA _ hx'
  have hi := (test_dir hφ w).1
  unfold IntegrableOn at hi ⊢
  rw [hprod] at hi ⊢
  apply hi.bdd_mul (c := A) hh
  filter_upwards [hh.ae_eq_mk, hb] with y he hy
  exact (congrArg norm he).trans_le hy

private def weakEntry (γ : ℝ) (U : Path) (φ : Test) (i : Fin 3) (y : ℝ × ℝ) :=
  U y.1 y.2 i * fderiv ℝ φ y (1,0) + flux γ (U y.1 y.2) i * fderiv ℝ φ y (0,1)

private theorem entry_zero (hU : Admissible γ L T U) (hφ : IsTest L T φ) (i : Fin 3) :
    Vanishes L T (weakEntry γ U φ i) := by
  have hc (j : Fin 3) : Continuous (fun u : State => u j) :=
    (EuclideanSpace.proj j : State →L[ℝ] ℝ).continuous
  have hm (j : Fin 3) := (hc j).measurable
  have hp : Measurable (pressure γ) :=
    (measurable_const.div (hm 0)).mul ((hm 2).sub (((hm 1).pow_const 2).div_const 2))
  have hf : Measurable (fun u => flux γ u i) := by
    fin_cases i
    · exact (hm 1).neg
    · exact hp
    · exact hp.mul (hm 1)
  exact ⟨(test_weight hU hφ (1,0) (hm i) (hc i).continuousOn).add
    (test_weight hU hφ (0,1) hf ((hc i).comp_continuousOn (flux_smooth γ).continuousOn)),
    hU.2.2.1 i φ hφ⟩

private theorem unit_flux_entry (ha : 0 < a) (hb : 0 < b) (γ z : ℝ) (u : State) (i : Fin 3) :
    unitTime a b * flux γ (unitMap a b z u) i =
      unitLinear a b z (flux γ u) i + unitTime a b * triple (-z) 0 0 i := by
  have he := congrArg (fun x : State => x i) (unit_flux ha hb γ z u)
  change unitTime a b * (flux γ (unitMap a b z u) i - triple (-z) 0 0 i) =
    unitLinear a b z (flux γ u) i at he
  rw [mul_sub] at he
  exact sub_eq_iff_eq_add.mp he

private theorem linear_entry (hU : Admissible γ L T U) (hφ : IsTest L T φ)
    (a b z : ℝ) (i : Fin 3) :
    Vanishes L T (fun y => unitLinear a b z (U y.1 y.2) i * fderiv ℝ φ y (1,0) +
      unitLinear a b z (flux γ (U y.1 y.2)) i * fderiv ℝ φ y (0,1)) := by
  simp only [unitLinear_apply]
  fin_cases i
  · convert (entry_zero hU hφ 0).mul a using 1
    funext y
    change a*U y.1 y.2 0 * _ + a*flux γ (U y.1 y.2) 0 * _ = _
    unfold weakEntry
    ring
  · convert (entry_zero hU hφ 1).mul (√(a*b)) using 1
    funext y
    change √(a*b)*U y.1 y.2 1 * _ + √(a*b)*flux γ (U y.1 y.2) 1 * _ = _
    unfold weakEntry
    ring
  · convert ((entry_zero hU hφ 2).mul (a*b)).add
      ((entry_zero hU hφ 1).mul (z*√(a*b))) using 1
    funext y
    change (a*b*U y.1 y.2 2+z*√(a*b)*U y.1 y.2 1) * _ +
      (a*b*flux γ (U y.1 y.2) 2+z*√(a*b)*flux γ (U y.1 y.2) 1) * _ = _
    unfold weakEntry
    ring

theorem unit_conservation (ha : 0 < a) (hb : 0 < b) (z : ℝ)
    (hU : Admissible γ L T U) (i : Fin 3) (hφ : IsTest L (unitTime a b*T) φ) :
    weak L (unitTime a b*T) (unitPath a b z U) (fun u => u i) (fun u => flux γ u i) φ = 0 := by
  rw [unit_weak ha hb z U _ _ hφ]
  have hψ := scaleT_test (r := unitTime a b) (Real.sqrt_pos.2 (div_pos ha hb)) hφ
  have h := ((linear_entry hU hψ a b z i).add
    ((test_dir hψ (1,0)).mul (triple 0 z (z^2/2) i))).add
    ((test_dir hψ (0,1)).mul (unitTime a b * triple (-z) 0 0 i))
  unfold weak
  refine Eq.trans (integral_congr_ae ?_) h.2
  filter_upwards with y
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  rw [unit_flux_entry ha hb, unit_affine, PiLp.add_apply]
  ring

private theorem unit_measurable (ha : 0 < a) (hb : 0 < b) (z : ℝ)
    (hU : Admissible γ L T U) :
    AEStronglyMeasurable (fun y : ℝ × ℝ => unitPath a b z U y.1 y.2)
      (volume.restrict (strip L (unitTime a b*T))) := by
  have hr : 0 < unitTime a b := Real.sqrt_pos.2 (div_pos ha hb)
  let r := unitTime a b
  have hmap : Measure.map (scaleT r) (volume.restrict (strip L T)) =
      ENNReal.ofReal r⁻¹ • volume.restrict (strip L (r*T)) := by
    rw [← Measure.restrict_smul, ← scaleT_volume hr, Measure.restrict_map
      (scaleT (unitTime a b)).continuous.measurable (show MeasurableSet (strip L (r*T)) from
        measurableSet_Ioo.prod measurableSet_Ioo),
      scaleT_preimage hr]
  have hm : MeasurableEmbedding (scaleT r) :=
    (scaleHomeo hr).toMeasurableEquiv.measurableEmbedding
  apply AEMeasurable.aestronglyMeasurable
  rw [← aemeasurable_smul_measure_iff (ENNReal.ofReal_pos.mpr (inv_pos.mpr hr)).ne',
    ← hmap, hm.aemeasurable_map_iff]
  have he : (fun y : ℝ × ℝ => unitPath a b z U y.1 y.2) ∘ scaleT r =
      unitMap a b z ∘ (fun y : ℝ × ℝ => U y.1 y.2) := by
    funext y
    simp only [r, Function.comp_apply, unitPath, scaleT_apply, mul_div_cancel_left₀ _ hr.ne']
  rw [he]
  exact (unit_smooth a b z).continuous.measurable.comp_aemeasurable hU.1.aemeasurable

/-- Equation (4.1) preserves distributional conservation, all smooth convex entropy
inequalities and the compact physical range required in the definition of admissibility. -/
theorem unit_admissible (hγ : 1 < γ) (ha : 0 < a) (hb : 0 < b) (z : ℝ)
    (hU : Admissible γ L T U) :
    Admissible γ L (unitTime a b*T) (unitPath a b z U) := by
  refine ⟨unit_measurable ha hb z hU, ?_, fun i _ h => unit_conservation ha hb z hU i h,
    fun _ _ h _ hφ hp => unit_inequality hγ ha hb z hU h hφ hp⟩
  obtain ⟨K,hK,hs,hv⟩ := hU.2.1
  refine ⟨unitMap a b z '' K, hK.image (unit_smooth a b z).continuous, ?_, ?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact (unit_physical ha hb γ z u).mpr (hs hu)
  intro t ht
  have hr : 0 < unitTime a b := Real.sqrt_pos.2 (div_pos ha hb)
  have ht' : t / unitTime a b ∈ Icc 0 T :=
    ⟨div_nonneg ht.1 hr.le, (div_le_iff₀ hr).mpr (by rw [mul_comm]; exact ht.2)⟩
  exact (hv _ ht').mono fun _ hx => mem_image_of_mem _ hx

end Glass
