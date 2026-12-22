import TraceSegment12
import TraceSign12
import SpatialIntegrable12

/-! The contribution of a shrinking window straddling a single spatial
jump. Use the actual mean and compare uniformly with the exact
linear-segment integral. The one-sided limit is the form needed in
the finite spatial covering argument. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass.JumpSign12

variable {L T t x y h ε δ a b γ ρ s : ℝ} {u v p : State} {f : Profile}
    {ψ : ℝ → ℝ} {U : Path}

theorem kernel_near (hg : 1 < γ) (hk : closedBall p ρ ⊆ {w | Physical γ w})
    (hd : Continuous ψ) (x : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y, |y-x| ≤ δ →
      ∀ w ∈ closedBall p ρ, ∀ u ∈ closedBall p ρ, ∀ v ∈ closedBall p ρ,
      ∀ w' ∈ closedBall p ρ, ∀ u' ∈ closedBall p ρ, ∀ v' ∈ closedBall p ρ,
      ‖w-w'‖ ≤ δ → ‖u-u'‖ ≤ δ → ‖v-v'‖ ≤ δ →
      ψ x * kernel γ w' u' v' - ε ≤ ψ y * kernel γ w u v := by
  let D := closedBall x 1 ×ˢ closedBall p ρ ×ˢ closedBall p ρ ×ˢ closedBall p ρ
  let G := fun z : ℝ × State × State × State => ψ z.1 * kernel γ z.2.1 z.2.2.1 z.2.2.2
  have hc : IsCompact D := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hG : ContinuousOn G D := (hd.comp continuous_fst).continuousOn.mul
    ((kernel_continuous hg hk).comp continuousOn_snd (fun _ hz => hz.2))
  obtain ⟨d,hpos,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hG) _ he
  refine ⟨min 1 (d/2),lt_min zero_lt_one (half_pos hpos),?_⟩
  intro y hy w hw u ha v hb w' hw' u' ha' v' hb' hm hl hr
  have h₁ : y ∈ closedBall x 1 := by
    rw [mem_closedBall,Real.dist_eq]
    exact hy.trans (min_le_left _ _)
  have h₂ : min 1 (d/2) < d := (min_le_right _ _).trans_lt (half_lt_self hpos)
  have h₃ := hu (y,w,u,v) ⟨h₁,hw,ha,hb⟩ (x,w',u',v')
    ⟨mem_closedBall_self zero_le_one,hw',ha',hb'⟩ (by
      simp only [Prod.dist_eq,Real.dist_eq,max_lt_iff]
      simp only [dist_eq_norm]
      exact ⟨hy.trans_lt h₂,hm.trans_lt h₂,hl.trans_lt h₂,hr.trans_lt h₂⟩)
  rw [Real.dist_eq] at h₃
  change |ψ y * kernel γ w u v - ψ x * kernel γ w' u' v'| < ε at h₃
  linarith only [abs_lt.mp h₃]

theorem point_sign (hg : 1 < γ) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {w | Physical γ w}) (hb : Near L p ρ f)
    (hd : Continuous ψ) (hn : ∀ x, 0 ≤ ψ x) (hs : SliceSign γ L f)
    (hx : x ∈ Ioo 0 L) (hu : u ∈ closedBall p ρ) (hv : v ∈ closedBall p ρ)
    (ht : SpatialTrace L f x u v) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, -ε ≤ ∫ y in Ioo (x-h) x, ψ y * fderiv ℝ (entropy γ)
      (rightMean h f y) (h⁻¹ • (flux γ (f y) - flux γ (f (y+h)))) := by
  obtain ⟨s,hRH,hS⟩ := hs x hx u v (hk hu) (hk hv) ht
  obtain ⟨δ,hδ,hc⟩ := kernel_near hg hk hd x he
  obtain ⟨a,b,ha,hb',htr⟩ := ht δ hδ
  have hf : ∀ᵐ z ∂dx L, f z ∈ closedBall p ρ := by
    simpa only [mem_closedBall,dist_eq_norm] using near_ae hr.le hb
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr htr.1.1)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr htr.1.2))] with h hh hsmall h₁ h₂
  change 0 < h at hh
  change h < x-a at h₁
  change h < b-x at h₂
  have hleft : a ≤ x-h := by linarith
  have hright : x ≤ b-h := by linarith
  have hl : h < L := by linarith only [ha,h₁,hx.2]
  have hsub : Ioo (x-h) x ⊆ Ioo 0 (L-h) :=
    Ioo_subset_Ioo (ha.trans hleft) (hright.trans (sub_le_sub hb' le_rfl))
  have hsub' : Ioo (x-h) x ⊆ Ioo 0 L := Ioo_subset_Ioo (ha.trans hleft) hx.2.le
  have hi' : IntegrableOn (fun y => ψ y * fderiv ℝ (entropy γ) (rightMean h f y)
      (h⁻¹ • (flux γ (f y) - flux γ (f (y+h))))) (Ioo 0 (L-h)) :=
    spatial_integrable hg hr hk hb hd hh hl
  have hi := hi'.mono_set hsub
  let K := fun y => kernel γ (bridge x h u v y) u v
  obtain ⟨hK,hval⟩ := bridge_integral hg hk hu hv hh hRH x
  have : IsFiniteMeasure (volume.restrict (Ioo (x-h) x)) := by infer_instance
  have hKi : IntegrableOn (fun y => ψ x * (h⁻¹ * K y)) (Ioo (x-h) x) :=
    (hK.const_mul _).const_mul _
  have hj : IntegrableOn (fun _ => h⁻¹ * ε) (Ioo (x-h) x) := integrable_const _
  calc
    -ε ≤ ∫ y in Ioo (x-h) x, ψ x * (h⁻¹ * K y) - h⁻¹ * ε := by
      rw [integral_sub hKi.integrable hj.integrable,integral_const_mul,setIntegral_const,
        Real.volume_real_Ioo_of_le (sub_le_self _ hh.le),sub_sub_cancel,smul_eq_mul,
        mul_inv_cancel_left₀ hh.ne']
      unfold K
      rw [hval]
      linarith only [mul_nonneg (hn x) hS]
    _ ≤ _ := by
      refine integral_mono_ae (hKi.integrable.sub hj.integrable) hi.integrable ?_
      have hboth := hf.and htr.2
      have hshift := New12.crop_ae (P := fun z => f z ∈ closedBall p ρ ∧
          (z ∈ Ioo a b → (z < x → ‖f z-u‖ ≤ δ) ∧ (x < z → ‖f z-v‖ ≤ δ)))
        (R := L-h) hh.le (by linarith) hboth
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_mono (Measure.restrict_mono hsub' le_rfl) hboth,
        ae_mono (Measure.restrict_mono hsub le_rfl) hshift] with y hy hy₁ hy₂
      rw [add_comm h y] at hy₂
      have hm := mean_range hh hl hb.1 hf
      rw [uIcc_of_le (sub_nonneg.mpr hl.le)] at hm
      have hy' : y ∈ Ioo a (b-h) := Ioo_subset_Ioo hleft hright hy
      have hya : y ∈ Ioo a b := ⟨hy'.1,hy.2.trans htr.1.2⟩
      have hyb : y+h ∈ Ioo a b := by constructor <;> linarith only [hy'.1,hy'.2,hh]
      have hxy : |y-x| ≤ δ := by
        rw [abs_le]
        constructor <;> linarith only [hy.1,hy.2,show h < δ from hsmall,hδ]
      have hc' := hc y hxy _ (hm (Ioo_subset_Icc_self (hsub hy))) _ hy₁.1 _ hy₂.1
        _ (bridge_inside hh hu hv (Ioo_subset_Icc_self hy)) _ hu _ hv
        (mean_bridge hh hy hy' ha hb' hb.1 htr) ((hy₁.2 hya).1 hy.2)
        ((hy₂.2 hyb).2 (by linarith only [hy.1]))
      change ψ x * (h⁻¹ * K y) - h⁻¹ * ε ≤ ψ y * fderiv ℝ (entropy γ)
        (rightMean h f y) (h⁻¹ • (flux γ (f y) - flux γ (f (y+h))))
      rw [map_smul,smul_eq_mul]
      unfold K kernel
      unfold kernel at hc'
      linarith only [mul_le_mul_of_nonneg_left hc' (inv_pos.mpr hh).le]

theorem point_sign_ae (hg : 1 < γ) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hm : StripMeasurable L T U)
    (hb : Budget L T p ρ U) (hl : TimeLip L T U) (hj : LiuAE γ L T U)
    (hd : Continuous ψ) (hn : ∀ x, 0 ≤ ψ x) :
    ∀ᵐ t ∂dx T, ∀ x ∈ Ioo 0 L, ∀ u ∈ closedBall p ρ, ∀ v ∈ closedBall p ρ,
      SpatialTrace L (U t) x u v → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ h : ℝ in 𝓝[>] 0, -ε ≤ ∫ y in Ioo (x-h) x, ψ y * fderiv ℝ (entropy γ)
        (rightMean h (U t) y) (h⁻¹ • (flux γ (U t y) - flux γ (U t (y+h)))) := by
  filter_upwards [slice_sign_ae hg hm hb hl hj,ae_restrict_mem measurableSet_Ioo] with t hs ht
  intro x hx u hu v hv
  exact point_sign hg hr hk (hb.2 t (Ioo_subset_Icc_self ht)) hd hn hs hx hu hv

end Glass.JumpSign12
