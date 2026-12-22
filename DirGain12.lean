import DirMass12
import DualPressure12
import RectOrder12
import Paper.Sections.SpaceTimeBV

/-! Local entropy production and spatial pressure variation as finite
regular measures. No loss of constant occurs on Borel sets. -/
noncomputable section
open Set MeasureTheory Glass.New12 Real
open scoped ENNReal
namespace Glass.EntropyLocal12

def entField (γ : ℝ) (U : Path) : Test := fun z => entropy γ (U z.1 z.2)

def EntropyBound (γ : ℝ) : Prop :=
  ∀ {L T : ℝ} {U : Path}, 0 < L → 0 < T → Admissible γ L T U → TimeContinuous L T U →
    ∀ φ, IsTest L T φ → (∀ z, |φ z| ≤ 1) →
      derivTest L T (entField γ U) (1,0) φ ≤
        ∫ x, entropy γ (U T x)-entropy γ (U 0 x) ∂dx L

variable {γ L T J a b S R C r ρ : ℝ} {U : Path} {p : State} {μ ν : Measure Plane}

theorem pressure_measure (hg : 1 < γ) (hp : Physical γ p) :
    ∃ r D : ℝ, 0 < r ∧ 0 < D ∧ ∀ L T ρ : ℝ, 0 < L → 0 < T → 0 < ρ → ρ ≤ r →
      ∀ U, Admissible γ L T U → Budget L T p ρ U →
      ∃ ν, VariationMeasure L T (logP γ U) (0,1) ν ∧ ν univ ≤ ENNReal.ofReal (D*ρ*T) := by
  obtain ⟨r,D,hr,hD,h⟩ := pressure_variation hg hp
  refine ⟨r,D,hr,hD,?_⟩
  intro L T ρ hL hT hρ hr U hu hb
  refine variation_exists (logP_integrable hu) ?_
  intro φ hφ h₁
  let E := fun u => log (pressure γ u)
  have hc (i : Fin 3) : Measurable (fun u : State => u i) :=
    (EuclideanSpace.proj i : State →L[ℝ] ℝ).continuous.measurable
  have hm : Measurable E := ((measurable_const.div (hc 0)).mul
    ((hc 2).sub (((hc 1).pow_const 2).div_const 2))).log
  have he : ContinuousOn E {u | Physical γ u} :=
    ((pressure_smooth γ).log (fun _ h => h.2.ne')).continuousOn
  refine (neg_le_abs _).trans (spatial_deriv_bound hu hb.1 hL hT hφ h₁ hm he ?_)
  intro t ht d hd hl
  rw [mul_comm,← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ d*(D*ρ)),
    ENNReal.ofReal_mul hd.le]
  exact (scalar_translation hd hl (fun x => E (U t x))).trans
    (mul_le_mul_right (h L ρ hρ hr _ (hb.2 t ht)) _)

theorem entropy_measure (hg : 1 < γ) (bound : EntropyBound γ) (hL : 0 < L) (hT : 0 < T)
    (hu : Admissible γ L T U) (hb : TimeContinuous L T U) :
    ∃ μ, VariationMeasure L T (entField γ U) (1,0) μ ∧
      μ univ ≤ ENNReal.ofReal (∫ x, entropy γ (U T x)-entropy γ (U 0 x) ∂dx L) := by
  refine variation_exists ?_ (bound hL hT hu hb)
  unfold entField
  simpa only [mul_one] using strip_integrable hu (entropy_measurable γ)
    (entropy_smooth hg).continuousOn (continuous_const (y := (1:ℝ)))

theorem pressure_rect (hv : VariationMeasure L T (logP γ U) (0,1) ν)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+S ≤ T) (hl : b+R ≤ L) :
    RectBound a b S R (logP γ U) (ν (cropRect a b S R)).toReal := by
  intro φ hd hc hs h₁
  have hsub : cropRect a b S R ⊆ strip L T :=
    Set.prod_mono (Ioo_subset_Ioo ha ht) (Ioo_subset_Ioo hb hl)
  rw [← derivTest_rect ha hb ht hl hs]
  exact hv.test (isOpen_Ioo.prod isOpen_Ioo) ⟨⟨hd,hc,hs.trans hsub⟩,hs,h₁⟩

theorem entropy_rect (bound : EntropyBound γ)
    (hu : Admissible γ L T U) (hc : TimeContinuous L T U)
    (hm : VariationMeasure L T (entField γ U) (1,0) μ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+S ≤ T) (hl : b+R ≤ L)
    (hS : 0 < S) (hR : 0 < R) :
    μ (cropRect a b S R) ≤ ENNReal.ofReal
      (∫ x in Ioo b (b+R), entropy γ (U (a+S) x)-entropy γ (U a x)) := by
  rw [hm.2.2 (cropRect a b S R) (isOpen_Ioo.prod isOpen_Ioo),← crop_entropy γ a b S R U]
  apply iSup_le
  rintro ⟨φ,hφ,hs,h₁⟩
  have hp : IsTest R S (fun z => φ ((a,b)+z)) := by
    refine ⟨hφ.1.comp (contDiff_const.add contDiff_id),
      hφ.2.1.comp_homeomorph (Homeomorph.addLeft (a,b)),?_⟩
    intro z hz
    have h := hs (tsupport_comp_subset_preimage
      (f := fun z : Plane => (a,b)+z) φ (continuous_const.add continuous_id) hz)
    change (a+z.1 ∈ Ioo a (a+S) ∧ b+z.2 ∈ Ioo b (b+R)) at h
    simpa only [strip,mem_prod,mem_Ioo,lt_add_iff_pos_right,add_lt_add_iff_left] using h
  have h := bound hR hS (crop_admissible ha hb ht hl hu) (crop_timeContinuous ha hb ht hl hc)
    _ hp (fun _ => h₁ _)
  apply ENNReal.ofReal_le_ofReal
  change derivTest L T (entField γ U) (1,0) φ ≤ _
  rw [derivTest,derivTest_rect ha hb ht hl hs,← crop_rect_integral]
  simp only [derivTest,fderiv_comp_add_left] at h
  exact h

theorem measure_gain (hg : 1 < γ) (bound : EntropyBound γ) (gain : LocalGain γ p r C)
    (hC : 0 < C) (hρ : 0 < ρ) (hr : ρ ≤ r) (hu : Admissible γ L T U)
    (hb : Budget L T p ρ U)
    (hm : VariationMeasure L T (entField γ U) (1,0) μ)
    (hv : VariationMeasure L T (logP γ U) (0,1) ν) :
    μ ≤ ENNReal.ofReal (C*ρ^2) • ν := by
  have : IsFiniteMeasure μ := hm.1
  have : IsFiniteMeasure ν := hv.1
  let A := ENNReal.ofReal (C*ρ^2)
  have : IsFiniteMeasure (A • ν) := by
    rw [isFiniteMeasure_iff,Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hrect (a b S R : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ b) (ht : a+S ≤ T) (hl : b+R ≤ L)
      (hS : 0 < S) (hR : 0 < R) : μ (cropRect a b S R) ≤ (A • ν) (cropRect a b S R) := by
    have h := (crop_dual_gain hg gain ha hx ht hl hS hR hρ hr hu hb (pressure_rect hv ha hx ht hl)).2
    refine (entropy_rect bound hu hb.1 hm ha hx ht hl hS hR).trans
      ((ENNReal.ofReal_le_ofReal h).trans_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C*ρ^2),ENNReal.ofReal_toReal (measure_ne_top ν _),
      Measure.smul_apply,smul_eq_mul]
  have he : ∀ᵐ x ∂μ, x ∈ strip L T := by
    rw [ae_iff]
    change μ (strip L T)ᶜ = 0
    rw [measure_compl (show MeasurableSet (strip L T) from measurableSet_Ioo.prod measurableSet_Ioo) (measure_ne_top _ _),
      hm.strip,tsub_self]
  refine Measure.le_iff.mpr ?_
  intro s hs
  have h := rectangle_order hrect (s ∩ strip L T) inter_subset_right
  rw [← Measure.restrict_apply hs,Measure.restrict_eq_self_of_ae_mem he] at h
  exact h.trans (measure_mono inter_subset_left)

end Glass.EntropyLocal12
