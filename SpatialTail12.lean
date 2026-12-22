import SpatialLower12

/-! For each slice and spatial test, all but finitely many jump windows
have uniformly negligible combined remainder. Any larger finite set of
interior points works after reducing the width. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass.JumpSign12
variable {γ L ρ h A ε : ℝ} {p : State} {f : Profile} {ψ : ℝ → ℝ}

private theorem absolute_remainder (hh : 0 < h) (hl : h < L) (hr : 0 < ρ) (hA : 0 ≤ A)
    (ht : tv L f ≤ ENNReal.ofReal ρ) {W : Set ℝ} (hm : MeasurableSet W)
    (hs : W ⊆ Ioo 0 (L-h)) {F : ℝ → ℝ} (hi : Integrable F (dx (L-h)))
    (ho : ∀ᵐ y ∂dx (L-h), y ∉ W → ‖F y‖ ≤ A * h⁻¹ * ‖f (y+h)-f y‖) :
    |(∫ y, F y ∂dx (L-h)) - ∫ y in W, F y| ≤ A*ρ := by
  let S := Ioo 0 (L-h)
  let G := fun y => A * h⁻¹ * ‖f (y+h)-f y‖
  have hfi : IntegrableOn F S := hi
  have hgi : IntegrableOn G S := (tv_difference_integrable hh.le ht).norm.const_mul _
  have hmon : ∀ᵐ y ∂volume.restrict (S \ W), ‖F y‖ ≤ G y := by
    have hsub : S \ W ⊆ S := sdiff_subset
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub ho,
      ae_restrict_mem (show MeasurableSet (S \ W) from measurableSet_Ioo.diff hm)]
      with y hy hy'
    exact hy hy'.2
  have hbound : ‖∫ y in S \ W, F y‖ ≤ A*ρ := by
    apply (norm_integral_le_integral_norm _).trans
    apply (integral_mono_ae ((hfi.mono_set sdiff_subset).norm)
      (hgi.mono_set sdiff_subset) hmon).trans
    apply (setIntegral_mono_set hgi (Eventually.of_forall (fun y => by
      change 0 ≤ A * h⁻¹ * ‖f (y+h)-f y‖
      positivity)) (Eventually.of_forall fun y hy => hy.1)).trans
    unfold G S
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (tv_translation hh hl hr ht) (by positivity :
      0 ≤ A*h⁻¹)).trans_eq ?_
    rw [mul_assoc,inv_mul_cancel_left₀ hh.ne']
  rw [setIntegral_sdiff hm hfi hs,Real.norm_eq_abs] at hbound
  exact hbound


private theorem windows_sum {s : Finset ℝ} (hs : ∀ x ∈ s, x ∈ Ioo 0 L) (F : ℝ → ℝ → ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Integrable (F h) (dx (L-h)) →
      windows s h ⊆ Ioo 0 (L-h) ∧
      (∫ y in windows s h, F h y) = ∑ x ∈ s, ∫ y in Ioo (x-h) x, F h y := by
  have hsub : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ s, Icc (x-h) x ⊆ Ioo 0 (L-h) := by
    refine (eventually_all_finset s).mpr fun x hx => ?_
    have ha : ∀ᶠ h : ℝ in 𝓝[>] 0, h < x :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hs x hx).1)
    have hb : ∀ᶠ h : ℝ in 𝓝[>] 0, h < L-x :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr (hs x hx).2))
    filter_upwards [ha,hb] with h ha hb
    exact fun y hy => ⟨(sub_pos.mpr ha).trans_le hy.1,hy.2.trans_lt (by linarith)⟩
  have hdis : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ s, ∀ z ∈ s, x ≠ z →
      Disjoint (Icc (x-h) x) (Icc (z-h) z) := by
    refine (eventually_all_finset s).mpr fun x _ =>
      (eventually_all_finset s).mpr fun z _ => ?_
    by_cases hn : x = z
    · exact Eventually.of_forall fun _ h => (h hn).elim
    have ha : ∀ᶠ h : ℝ in 𝓝[>] 0, h < |x-z| :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr hn)))
    filter_upwards [ha] with h hh
    intro _
    refine Set.disjoint_left.mpr (fun y hy hy' => ?_)
    rcases lt_or_gt_of_ne hn with hlt|hgt
    · rw [abs_of_neg (sub_neg.mpr hlt)] at hh
      linarith [hy.2,hy'.1]
    · rw [abs_of_pos (sub_pos.mpr hgt)] at hh
      linarith [hy.1,hy'.2]
  filter_upwards [hsub,hdis] with h hi hdis
  intro hfi
  have hfi' : IntegrableOn (F h) (Ioo 0 (L-h)) := hfi
  refine ⟨iUnion₂_subset hi,?_⟩
  unfold windows
  rw [integral_biUnion_finset s (s := fun x => Icc (x-h) x)
    (fun _ _ => measurableSet_Icc) (fun x hx z hz hn => hdis x hx z hz hn)
    (fun x hx => hfi'.mono_set (hi x hx))]
  exact Finset.sum_congr rfl fun _ _ => integral_Icc_eq_integral_Ioo

theorem spatial_tail (hg : 1 < γ) (hL : 0 < L) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Near L p ρ f)
    (hd : Continuous ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ioo 0 L)
    (hε : 0 < ε) :
    ∃ s : Finset ℝ, (∀ x ∈ s, x ∈ Ioo 0 L) ∧ ∀ t : Finset ℝ, s ⊆ t →
      (∀ x ∈ t, x ∈ Ioo 0 L) → ∀ᶠ h : ℝ in 𝓝[>] 0,
      |(∫ y, spatialRate γ ψ f h y ∂dx (L-h)) -
        ∑ x ∈ t, ∫ y in Ioo (x-h) x, spatialRate γ ψ f h y| ≤ ε := by
  obtain ⟨g,heq,ht⟩ := near_traces hr hb
  obtain ⟨C,hC,haway⟩ := rate_away hg hr hk hb hd
  let η := ε / (C*ρ)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨s,hsub,hcover⟩ := finite_windows hc hs ht hη
  refine ⟨s,hsub,fun t hst htn => ?_⟩
  have hl : ∀ᶠ h : ℝ in 𝓝[>] 0, h < L :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hL)
  filter_upwards [windows_sum htn (spatialRate γ ψ f),hcover,hl,self_mem_nhdsWithin]
    with h hw hcover hl hh
  change 0 < h at hh
  have hi : Integrable (spatialRate γ ψ f h) (dx (L-h)) :=
    spatial_integrable hg hr hk hb hd hh hl
  obtain ⟨hinside,hlo⟩ := hw hi
  have htv : tv L f ≤ ENNReal.ofReal ρ := (le_add_left le_rfl).trans hb.2
  have hsub' : windows s h ⊆ windows t h := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨x,hst hx,hxy⟩
  rw [← hlo]
  refine (absolute_remainder hh hl hr (mul_pos hC hη).le htv
    (windows_measurable t h) hinside hi (haway η h hη hh hl g heq _
      (fun y hy hn => hcover y hy (fun H => hn (hsub' H))))).trans_eq ?_
  rw [mul_comm C η,mul_assoc]
  exact div_mul_cancel₀ _ (by positivity)

end Glass.JumpSign12
