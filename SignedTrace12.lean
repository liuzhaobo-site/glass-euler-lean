import SliceTime12
import SliceDCT12
import Paper.Sections.VerticalEntropy

noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff
namespace Glass.JumpSign12
variable {γ L T ρ h r : ℝ} {p : State} {U : Path} {φ : Test}

theorem signed_trace_error (hg : 1 < γ) (hK : closedBall p r ⊆ {u | Physical γ u}) :
    ∃ B : ℝ, 0 < B ∧ ∀ L ρ h : ℝ, 0 < ρ → ρ ≤ r → 0 < h → h < L →
      ∀ f, Near L p ρ f → ∀ ψ : ℝ → ℝ, Continuous ψ → tsupport ψ ⊆ Ioo 0 (L-h) →
      ∀ A : ℝ, 0 ≤ A → (∀ x, ‖ψ x‖ ≤ A) →
      |(∫ x, ψ x * entropy γ (f x) ∂dx L) -
        (∫ x, ψ x * entropy γ (rightMean h f x) ∂dx (L-h))| ≤ A * (B*h*ρ) := by
  have hd : ContDiffOn ℝ 1 (entropy γ) {u | Physical γ u} :=
    (entropy_smooth hg).of_le (by decide)
  obtain ⟨M,hM⟩ := ((hd.locallyLipschitzOn (physical_convex hg)).mono
    hK).exists_lipschitzOnWith_of_compact (isCompact_closedBall p r)
  refine ⟨(M : ℝ)/2 + 1, by positivity, ?_⟩
  intro L ρ h hρ hρr hh hl f hf ψ hψ hs A hA hψb
  have hb : ∀ᵐ x ∂dx L, f x ∈ closedBall p r := by
    filter_upwards [near_ae hρ.le hf] with x hx
    rw [mem_closedBall, dist_eq_norm]
    exact hx.trans hρr
  have hi := mean_trace_integrable hg hK hh hl hf.1 hb hψ
  have hsub : Ioo 0 (L-h) ⊆ Ioo 0 L := Ioo_subset_Ioo le_rfl (sub_le_self L hh.le)
  have hmeas : dx (L-h) ≤ dx L := Measure.restrict_mono hsub le_rfl
  have hi' : Integrable (fun x => ψ x * entropy γ (f x)) (dx (L-h)) :=
    ((local_entropy_integrable hg hK hf.1 hb).mono_measure hmeas).bdd_mul
      hψ.aestronglyMeasurable (Eventually.of_forall hψb)
  have he : (∫ x, ψ x * entropy γ (f x) ∂dx L) =
      ∫ x, ψ x * entropy γ (f x) ∂dx (L-h) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub
    exact fun x hx => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport
      (mt (@hs x) hx.2)) _
  have hdiff := ((rightMean_integrable h hf.1).sub (hf.1.mono_measure hmeas)).norm
  have hm := mean_range hh hl hf.1 hb
  rw [uIcc_of_le (sub_nonneg.mpr hl.le)] at hm
  rw [he, ← integral_sub hi' hi, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae (hi'.sub hi).norm ((hdiff.const_mul (M : ℝ)).const_mul A) ?_).trans ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hsub hb] with x hx hx'
    change ‖ψ x * entropy γ (f x) - ψ x * entropy γ (rightMean h f x)‖ ≤
      A * ((M : ℝ) * ‖rightMean h f x - f x‖)
    rw [← mul_sub, norm_mul, norm_sub_rev]
    exact mul_le_mul (hψb x)
      (hM.norm_sub_le (hm (Ioo_subset_Icc_self hx)) hx') (norm_nonneg _) hA
  · have ht : tv L f ≤ ENNReal.ofReal ρ := (le_add_left le_rfl).trans hf.2
    simp only [Pi.sub_apply, integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ hA
    refine (mul_le_mul_of_nonneg_left (rightMean_translation hh hl hρ ht) M.coe_nonneg).trans ?_
    linarith only [mul_pos hh hρ]

theorem derivative_support (hL : 0 < L) (hp : IsTest L T φ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ,
      tsupport (fun x => fderiv ℝ φ (t,x) (1,0)) ⊆ Ioo 0 (L-h) := by
  let K := Prod.snd '' tsupport φ
  have hx : K ⊆ Ioo 0 L := image_subset_iff.mpr fun z hz => (hp.2.2 hz).2
  have hc : IsCompact K := hp.2.1.image continuous_snd
  obtain ⟨a,ha,hm⟩ := (hc.insert 0).exists_isGreatest (insert_nonempty _ _)
  have ha' : a < L := by
    rcases ha with rfl | ha
    · exact hL
    exact (hx ha).2
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ha')] with h hh
  intro t x h'
  have ht : (t,x) ∈ tsupport (fun z => fderiv ℝ φ z (1,0)) :=
    tsupport_comp_subset_preimage (f := fun x => (t,x)) _
      (continuous_const.prodMk continuous_id) h'
  have hs : x ∈ K := mem_image_of_mem Prod.snd (tsupport_fderiv_apply_subset ℝ (1,0) ht)
  exact ⟨(hx hs).1,lt_of_le_of_lt (hm (mem_insert_of_mem _ hs)) (by linarith [hh.2])⟩

theorem paired_bound (hg : 1 < γ) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Budget L T p ρ U)
    (hp : IsTest L T φ) :
    ∃ B : ℝ, ∀ h : ℝ, 0 < h → h < L → ∀ t ∈ Icc 0 T, ‖rate γ L U (fun x => φ (t,x)) h t‖ ≤ B := by
  obtain ⟨C,_,hs⟩ := slope_control hg hk
  obtain ⟨A,hA⟩ := hp.2.1.exists_bound_of_continuous hp.1.continuous
  obtain ⟨M,hM,hder⟩ := meanDS_bounds hg hk
  refine ⟨|A| * (M * (C*ρ)),?_⟩
  intro h hh hl t ht
  obtain ⟨hi,he⟩ := hs L h hr hh hl U t (hb.2 t ht)
  have hd := hder L h hh hl _ (hb.2 t ht).1 (ball_slice hr hb ht)
  unfold rate
  refine (norm_integral_le_of_norm_le (g := fun x => |A| * (M * ‖meanSlope γ h U t x‖))
    ((hi.norm.const_mul M).const_mul |A|) ?_).trans ?_
  · filter_upwards [hd] with x hx
    rw [norm_mul]
    exact mul_le_mul ((hA (t,x)).trans (le_abs_self _))
      (((meanDS γ h (U t) x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hx.1 (norm_nonneg _))) (norm_nonneg _) (abs_nonneg _)
  rw [integral_const_mul,integral_const_mul]
  gcongr

end Glass.JumpSign12
