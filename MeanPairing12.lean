import SliceDCT12
import SliceTime12
import Paper.Sections.VerticalEntropy

/-! Weak time derivative for spatial right averages. Tests may depend
jointly on the two coordinates. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff
namespace Glass.JumpSign12
variable {γ L T ρ h : ℝ} {p : State} {U : Path} {φ : Test}

def pairRate (γ L : ℝ) (U : Path) (φ : Test) (h t : ℝ) :=
  rate γ L U (fun x => φ (t,x)) h t

def pairTrace (γ L : ℝ) (U : Path) (φ : Test) (h t : ℝ) :=
  ∫ x, entropy γ (rightMean h (U t) x) * fderiv ℝ φ (t,x) (1,0) ∂dx (L-h)

theorem paired (hg : 1 < γ) (hT : 0 < T) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Budget L T p ρ U)
    (hu : Conserved γ L T U) (hp : IsTest L T φ) (hh : 0 < h) (hl : h < L) :
    Integrable (pairRate γ L U φ h) (dx T) ∧ Integrable (pairTrace γ L U φ h) (dx T) ∧
    (∫ t, pairRate γ L U φ h t ∂dx T) =
      -(∫ t, pairTrace γ L U φ h t ∂dx T) := by
  have hx (t) (ht : t ∈ Icc 0 T) (x) (hx : x ∈ Ioo 0 (L-h)) :
      rightMean h (U t) x ∈ closedBall p ρ :=
    mean_range hh hl (hb.2 _ ht).1 (ball_slice hr hb ht)
      (by rw [uIcc_of_le (sub_nonneg.mpr hl.le)]; exact Ioo_subset_Icc_self hx)
  have hi := Conserved.meanStrip_integrable hg hT hh hl hu hb.1
    (isCompact_closedBall p ρ) hk hx (continuous_const (y := (1:ℝ)))
  simp only [one_mul] at hi
  obtain ⟨A,hA⟩ := hp.2.1.exists_bound_of_continuous hp.1.continuous
  have hj := hi.bdd_mul hp.1.continuous.aestronglyMeasurable (Eventually.of_forall hA)
  have hs : MeasurableSet (strip (L-h) T) := measurableSet_Ioo.prod measurableSet_Ioo
  have hm : MapsTo (fun z => rightMean h (U z.1) z.2) (strip (L-h) T) (closedBall p ρ) :=
    fun z hz => hx z.1 (Ioo_subset_Icc_self hz.1) z.2 hz.2
  have hc : Continuous (fun z => fderiv ℝ φ z (1,0)) :=
    (hp.1.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨B,hB⟩ := (isCompact_closedBall p ρ).exists_bound_of_continuousOn
    ((entropy_smooth hg).continuousOn.mono hk)
  have hm' := ((entropy_smooth hg).continuousOn.mono hk).comp
    (rightMean_strip_continuous hh hl hb.1) hm
  have hD := ((isCompact_Icc (a := 0) (b := T)).prod
    (isCompact_Icc (a := 0) (b := L-h))).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨D,hD⟩ := hD
  have : IsFiniteMeasure (dx T) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx (L-h)) := by unfold dx; infer_instance
  have hμ : volume.restrict (strip (L-h) T) = (dx T).prod (dx (L-h)) := by
    rw [Measure.volume_eq_prod,strip,dx,dx,← Measure.prod_restrict]
  have : IsFiniteMeasure (volume.restrict (strip (L-h) T)) := by rw [hμ]; infer_instance
  have hI : Integrable (fun z => entropy γ (rightMean h (U z.1) z.2) *
      fderiv ℝ φ z (1,0)) (volume.restrict (strip (L-h) T)) := by
    refine (integrable_const (|B| * |D|)).mono'
      ((hm'.mul hc.continuousOn).aestronglyMeasurable hs) ?_
    filter_upwards [ae_restrict_mem hs] with z hz
    rw [norm_mul]
    exact mul_le_mul ((hB _ (hm hz)).trans (le_abs_self _))
      ((hD _ ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩).trans (le_abs_self _))
      (norm_nonneg _) (abs_nonneg _)
  rw [hμ] at hj hI
  refine ⟨hj.integral_prod_left,hI.integral_prod_left,?_⟩
  have ha := Conserved.mean_evolution hg (hh.trans hl) hT hh hu hb.1
  unfold pairRate rate pairTrace
  conv_lhs => rw [integral_integral_swap hj]
  conv_rhs => rw [integral_integral_swap hI,← integral_neg]
  apply integral_congr_ae
  filter_upwards [ha,ae_restrict_mem measurableSet_Ioo] with x hxx hx'
  let F := fun t => rightMean h (U t) x
  have hsub : F '' uIcc 0 T ⊆ closedBall p ρ := by
    rw [uIcc_of_le hT.le]
    exact image_subset_iff.mpr fun t ht => hx _ ht _ hx'
  have hd : ContDiffOn ℝ 1 (entropy γ) {u | Physical γ u} :=
    (entropy_smooth hg).of_le (by decide)
  obtain ⟨C,hC⟩ := ((hd.locallyLipschitzOn (physical_convex hg)).mono hk).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall p ρ)
  have hac : AbsolutelyContinuousOnInterval (entropy γ ∘ F) 0 T :=
    hC.comp_absolutelyContinuousOnInterval (image_subset_iff.mp hsub) hxx.1
  have ha' : AbsolutelyContinuousOnInterval (fun s => entropy γ (rightMean h (U s) x)) 0 T := hac
  rw [(vertical_parts hT.le hp x ha').2,neg_neg]
  apply integral_congr_ae
  filter_upwards [hxx.2,ae_restrict_mem measurableSet_Ioo] with t ht ht'
  have hd' := (hd.contDiffAt ((physical_open hg).mem_nhds
    (hk (hx t (Ioo_subset_Icc_self ht') x hx')))).differentiableAt one_ne_zero
  symm
  have hq := (hd'.hasFDerivAt.comp_hasDerivAt t ht).deriv
  rw [mul_comm]
  exact congrArg (fun y => φ (t,x) * y) hq

end Glass.JumpSign12
