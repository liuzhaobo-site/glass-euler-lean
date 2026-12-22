import Paper.Sections.Restrict
import Paper.Sections.JoinTest
import Paper.Sections.SpaceScale

/-! Translation from any interior rectangle to the standard strip.
The compact physical range and joint essential amplitude-variation
budget survive restriction with no increase. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff ENNReal Topology

namespace Glass.New12

def crop (U : Path) (a b : ℝ) : Path := fun t x => U (a+t) (b+x)

variable {γ L T a b R S ρ : ℝ} {U : Path} {p : State} {f g : Profile}

theorem crop_preserving (b R : ℝ) :
    MeasurePreserving (fun x => b+x) (dx R) (volume.restrict (Ioo b (b+R))) := by
  have h := (measurePreserving_add_left volume b).restrict_preimage
    (measurableSet_Ioo : MeasurableSet (Ioo b (b+R)))
  have he : (fun x => b+x) ⁻¹' Ioo b (b+R) = Ioo 0 R := by
    ext x
    simp only [mem_preimage,mem_Ioo,lt_add_iff_pos_right,add_lt_add_iff_left]
  rw [he] at h
  exact h

theorem crop_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b R : ℝ) (f : ℝ → E) :
    (∫ x, f (b+x) ∂dx R) = ∫ x in Ioo b (b+R), f x :=
  (crop_preserving b R).integral_comp
    (Homeomorph.addLeft b).isClosedEmbedding.measurableEmbedding f

theorem crop_ae (hb : 0 ≤ b) (hl : b+R ≤ L)
    {P : ℝ → Prop} (h : ∀ᵐ x ∂dx L, P x) : ∀ᵐ x ∂dx R, P (b+x) :=
  (crop_preserving b R).quasiMeasurePreserving.ae
    (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo hb hl) le_rfl) h)

theorem crop_integrable (hb : 0 ≤ b) (hl : b+R ≤ L)
    (h : Integrable f (dx L)) : Integrable (fun x => f (b+x)) (dx R) :=
  (crop_preserving b R).integrable_comp_of_integrable
    (IntegrableOn.mono_set h (Ioo_subset_Ioo hb hl))

theorem crop_tv (hb : 0 ≤ b) (hl : b+R ≤ L) (f : Profile) :
    tv R (fun x => f (b+x)) ≤ tv L f := by
  unfold tv
  apply le_iInf
  rintro ⟨g,hg⟩
  have he : SliceEq R (fun x => f (b+x)) (fun x => g (b+x)) :=
    crop_ae hb hl (P := fun x => f x = g x) hg
  refine (iInf_le (fun t : {t : Profile // SliceEq R (fun x => f (b+x)) t} =>
    eVariationOn t.val (Ioo 0 R)) ⟨fun x => g (b+x),he⟩).trans ?_
  exact eVariationOn.comp_le_of_monotoneOn g (fun x => b+x)
    (fun _ _ _ _ h => by dsimp; gcongr)
    (fun x hx => ⟨add_pos_of_nonneg_of_pos hb hx.1,
      lt_of_lt_of_le (by dsimp; gcongr; exact hx.2) hl⟩)

theorem crop_amplitude {E : Type*} [NormedAddCommGroup E]
    (hb : 0 ≤ b) (hl : b+R ≤ L) (f : ℝ → E) :
    eLpNorm (fun x => f (b+x)) ∞ (dx R) ≤ eLpNorm f ∞ (dx L) := by
  have he : MeasurableEmbedding (fun x => b+x) :=
    (Homeomorph.addLeft b).isClosedEmbedding.measurableEmbedding
  have h := he.eLpNorm_map_measure (g := f) (p := ∞) (μ := dx R)
  rw [(crop_preserving b R).map_eq] at h
  exact h.symm.trans_le (eLpNorm_mono_measure f
    (Measure.restrict_mono (Ioo_subset_Ioo hb hl) le_rfl))

theorem crop_near (hb : 0 ≤ b) (hl : b+R ≤ L) (h : Near L p ρ f) :
    Near R p ρ (fun x => f (b+x)) :=
  ⟨crop_integrable hb hl h.1,(add_le_add (crop_amplitude hb hl (fun x => f x - p))
    (crop_tv hb hl f)).trans h.2⟩

theorem crop_l1 (hb : 0 ≤ b) (hl : b+R ≤ L)
    (hf : Integrable f (dx L)) (hg : Integrable g (dx L)) :
    l1 R (fun x => f (b+x)) (fun x => g (b+x)) ≤ l1 L f g := by
  unfold l1
  rw [crop_integral b R (fun x => ‖f x - g x‖)]
  exact setIntegral_mono_set (f := fun x => ‖f x - g x‖) (hf.sub hg).norm
    (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ hx => Ioo_subset_Ioo hb hl hx)

private theorem crop_clock (ha : 0 ≤ a) (ht : a+S ≤ T) :
    MapsTo (fun t => a+t) (Icc 0 S) (Icc 0 T) :=
  fun t h => ⟨add_nonneg ha h.1,le_trans (by dsimp; gcongr; exact h.2) ht⟩

theorem crop_timeContinuous (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+S ≤ T) (hl : b+R ≤ L)
    (hu : TimeContinuous L T U) : TimeContinuous R S (crop U a b) := by
  intro s hs
  have hs' := hu _ (crop_clock ha ht hs)
  have hc : ContinuousWithinAt (fun t => a+t) (Icc 0 S) s :=
    (continuous_const.add continuous_id).continuousWithinAt
  have h := hs'.2.comp (hc.tendsto_nhdsWithin (crop_clock ha ht))
  refine ⟨crop_integrable hb hl hs'.1, squeeze_zero'
    (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ h⟩
  filter_upwards [self_mem_nhdsWithin] with t ht'
  exact crop_l1 hb hl (hu _ (crop_clock ha ht ht')).1 hs'.1

theorem crop_budget (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+S ≤ T) (hl : b+R ≤ L)
    (hu : Budget L T p ρ U) : Budget R S p ρ (crop U a b) :=
  ⟨crop_timeContinuous ha hb ht hl hu.1,
    fun _ h => crop_near hb hl (hu.2 _ (crop_clock ha ht h))⟩

def cropRect (a b S R : ℝ) := Ioo a (a+S) ×ˢ Ioo b (b+R)

theorem crop_rect_preserving (a b S R : ℝ) :
    MeasurePreserving (fun z : ℝ × ℝ => (a,b)+z) (volume.restrict (strip R S))
      (volume.restrict (cropRect a b S R)) := by
  rw [Measure.volume_eq_prod,strip,cropRect,← Measure.prod_restrict,← Measure.prod_restrict]
  have : IsFiniteMeasure (dx S) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx R) := by unfold dx; infer_instance
  exact (crop_preserving a S).prod (crop_preserving b R)

theorem crop_rect_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b S R : ℝ) (f : ℝ × ℝ → E) :
    (∫ z in strip R S, f ((a,b)+z)) = ∫ z in cropRect a b S R, f z :=
  (crop_rect_preserving a b S R).integral_comp
    (Homeomorph.addLeft (a,b)).isClosedEmbedding.measurableEmbedding f

def cropTest (a b : ℝ) (φ : Test) : Test := fun z => φ (z + (-(a,b)))

theorem crop_test {φ : Test} (hφ : IsTest R S φ) (a b : ℝ) :
    ContDiff ℝ ∞ (cropTest a b φ) ∧ HasCompactSupport (cropTest a b φ) ∧
      tsupport (cropTest a b φ) ⊆ cropRect a b S R := by
  refine ⟨hφ.1.comp (contDiff_id.add contDiff_const),
    hφ.2.1.comp_homeomorph (Homeomorph.addRight (-(a,b))),?_⟩
  intro z hz
  have hh := hφ.2.2 (tsupport_comp_subset_preimage
    (f := fun w : ℝ × ℝ => w + (-(a,b))) φ (continuous_id.add continuous_const) hz)
  change (z.1 + -a ∈ Ioo 0 S ∧ z.2 + -b ∈ Ioo 0 R) at hh
  exact ⟨⟨by linarith only [hh.1.1],by linarith only [hh.1.2]⟩,
    ⟨by linarith only [hh.2.1],by linarith only [hh.2.2]⟩⟩

theorem crop_weak (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+S ≤ T) (hl : b+R ≤ L)
    {φ : Test} (hφ : IsTest R S φ) (U : Path) (E Q : State → ℝ) :
    weak R S (crop U a b) E Q φ = weak L T U E Q (cropTest a b φ) := by
  have hsub : cropRect a b S R ⊆ strip L T :=
    Set.prod_mono (Ioo_subset_Ioo ha ht) (Ioo_subset_Ioo hb hl)
  have hz (z) (h : z ∉ cropRect a b S R) : weakFn U E Q (cropTest a b φ) z = 0 := by
    rw [weakFn, fderiv_of_notMem_tsupport ℝ (mt (@(crop_test hφ a b).2.2 z) h)]
    simp
  change _ = ∫ z in strip L T, weakFn U E Q (cropTest a b φ) z
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z h => hz z (mt (@hsub z) h)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz,← crop_rect_integral]
  have hd (z : ℝ × ℝ) : fderiv ℝ (cropTest a b φ) ((a,b)+z) = fderiv ℝ φ z := by
    unfold cropTest
    rw [fderiv_comp_add_right,add_comm (a,b) z,add_neg_cancel_right]
  simp only [weakFn,hd]
  rfl

theorem crop_admissible (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+S ≤ T) (hl : b+R ≤ L)
    (hu : Admissible γ L T U) : Admissible γ R S (crop U a b) := by
  have hsub : cropRect a b S R ⊆ strip L T :=
    Set.prod_mono (Ioo_subset_Ioo ha ht) (Ioo_subset_Ioo hb hl)
  have htest {φ : Test} (h : IsTest R S φ) : IsTest L T (cropTest a b φ) :=
    ⟨(crop_test h a b).1,(crop_test h a b).2.1,(crop_test h a b).2.2.trans hsub⟩
  obtain ⟨K,hK,hp,hv⟩ := hu.2.1
  refine ⟨(hu.1.mono_measure (Measure.restrict_mono hsub le_rfl)).comp_quasiMeasurePreserving
    (crop_rect_preserving a b S R).quasiMeasurePreserving,
    ⟨K,hK,hp,fun t h => crop_ae hb hl (P := fun x => U (a+t) x ∈ K)
      (hv _ (crop_clock ha ht h))⟩,?_,?_⟩
  · intro i φ h
    rw [crop_weak ha hb ht hl h]
    exact hu.2.2.1 i _ (htest h)
  · intro E Q hq φ h hn
    rw [crop_weak ha hb ht hl h]
    exact hu.2.2.2 E Q hq _ (htest h) (fun z => hn _)

end Glass.New12
