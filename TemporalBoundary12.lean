import StrongSection12
import Paper.Sections.ConeIntegral
import Paper.Sections.Charts

/-! The same Borel controls are strong traces with values in L¹ of time. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace Glass.Boundary12
variable {γ L T a : ℝ} {U w : Path} {K : Set State} {b : Icc (0:ℝ) T → State}

def Temporal (L a : ℝ) (hT : 0 < T) (U : Path) (b : Icc (0:ℝ) T → State) : Prop :=
  (∀ᵐ x ∂dx L, Integrable (fun t => U t x) (dx T)) ∧
  Integrable (fun t => b (projIcc 0 T hT.le t)) (dx T) ∧
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᵐ x ∂dx L, |x-a| < r →
    (∫ t, ‖U t x - b (projIcc 0 T hT.le t)‖ ∂dx T) ≤ ε

theorem temporal (hT : 0 < T)
    (hU : AEStronglyMeasurable (fun z : ℝ × ℝ => U z.1 z.2) (volume.restrict (strip L T)))
    (hK : IsCompact K) (hu : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, U t x ∈ K)
    (hb : Measurable b) (hv : ∀ t, b t ∈ K)
    (ht : ∀ t, Interior L a (U t.val) (b t)) :
    Temporal L a hT U b := by
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx T) := by unfold dx; infer_instance
  obtain ⟨C,hC⟩ := hK.isBounded.exists_norm_le
  let B (t : ℝ) := b (projIcc 0 T hT.le t)
  have hB : Measurable B := hb.comp continuous_projIcc.measurable
  have h₀ : 0 ≤ C := (norm_nonneg _).trans (hC _ (hv (projIcc 0 T hT.le 0)))
  rw [Measure.volume_eq_prod,strip,← Measure.prod_restrict] at hU
  change AEStronglyMeasurable _ ((dx T).prod (dx L)) at hU
  let Y := hU.mk (fun z : ℝ × ℝ => U z.1 z.2)
  have hm : Measurable Y := hU.stronglyMeasurable_mk.measurable
  have he : (fun z : ℝ × ℝ => U z.1 z.2) =ᵐ[(dx T).prod (dx L)] Y := hU.ae_eq_mk
  have hx : ∀ᵐ t ∂dx T, ∀ᵐ x ∂dx L, Y (t,x) ∈ K := by
    filter_upwards [Measure.ae_ae_of_ae_prod he,ae_restrict_mem measurableSet_Ioo] with t he' ht'
    filter_upwards [he',hu t (Ioo_subset_Icc_self ht')] with x he'' hx
    exact he'' ▸ hx
  have hy : ∀ᵐ z ∂(dx T).prod (dx L), Y z ∈ K :=
    (Measure.ae_prod_iff_ae_ae (hm hK.measurableSet)).mpr hx
  have hi : Integrable (fun z : ℝ × ℝ => U z.1 z.2) ((dx T).prod (dx L)) := by
    refine (integrable_const C).mono' hU ?_
    filter_upwards [he,hy] with z he' hz
    exact (congrArg norm he').trans_le (hC _ hz)
  refine ⟨hi.prod_left_ae,(integrable_const C).mono' hB.aestronglyMeasurable
    (Eventually.of_forall fun t => hC _ (hv _)),?_⟩
  let F (z : ℝ × ℝ) := ‖Y z - B z.1‖
  have hm' : Measurable F := (hm.sub (hB.comp measurable_fst)).norm
  have hbb : ∀ᵐ t ∂dx T, ∀ᵐ x ∂dx L, F (t,x) ≤ C+C := by
    filter_upwards [hx] with t h
    filter_upwards [h] with x hx'
    exact (norm_sub_le _ _).trans (add_le_add (hC _ hx') (hC _ (hv _)))
  have hlim : ∀ᵐ t ∂dx T, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
      ∀ᵐ x ∂dx L, |x-a| < r → F (t,x) ≤ ε := by
    filter_upwards [Measure.ae_ae_of_ae_prod he,ae_restrict_mem measurableSet_Ioo] with t he' ht'
    intro ε hε
    obtain ⟨r,hr,h⟩ := ht ⟨t,Ioo_subset_Icc_self ht'⟩ _ hε
    refine ⟨r,hr,?_⟩
    filter_upwards [h,he'] with x h' he''
    simp only [F,B,projIcc_of_mem hT.le (Ioo_subset_Icc_self ht'),← he'']
    exact h'
  intro ε hε
  obtain ⟨r,hr,h⟩ := strong_section hm' (add_nonneg h₀ h₀) hbb hlim ε hε
  refine ⟨r,hr,?_⟩
  have hswap : ∀ᵐ x ∂dx L, ∀ᵐ t ∂dx T, U t x = Y (t,x) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)
  filter_upwards [h,hswap] with x h' he' hx'
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (h' hx')
  filter_upwards [he'] with t he''
  rw [he'']

end Glass.Boundary12
