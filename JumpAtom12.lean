import TracePoint12
import SpatialSide12

/-! Recover the full local entropy production, not merely its sign,
from the mean-slope integral at a single spatial jump. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass.JumpSign12

variable {L T t x y h ε δ a b γ ρ s : ℝ} {u v p : State} {f : Profile}
    {ψ : ℝ → ℝ} {U : Path}

private theorem atom_lower (hg : 1 < γ) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {w | Physical γ w}) (hb : Near L p ρ f)
    (hd : Continuous ψ) (hRH : s • (v-u) = flux γ v - flux γ u)
    (hx : x ∈ Ioo 0 L) (hu : u ∈ closedBall p ρ) (hv : v ∈ closedBall p ρ)
    (ht : SpatialTrace L f x u v) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ψ x * (-s * (entropy γ v - entropy γ u)) - ε ≤ ∫ y in Ioo (x-h) x, ψ y * fderiv ℝ (entropy γ)
      (rightMean h f y) (h⁻¹ • (flux γ (f y) - flux γ (f (y+h)))) := by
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
    ψ x * (-s * (entropy γ v - entropy γ u)) - ε ≤ ∫ y in Ioo (x-h) x, ψ x * (h⁻¹ * K y) - h⁻¹ * ε := by
      rw [integral_sub hKi.integrable hj.integrable,integral_const_mul,setIntegral_const,
        Real.volume_real_Ioo_of_le (sub_le_self _ hh.le),sub_sub_cancel,smul_eq_mul,
        mul_inv_cancel_left₀ hh.ne']
      unfold K
      rw [hval]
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


def jumpGain (γ L : ℝ) (f : Profile) (x : ℝ) :=
  if x ∈ Ioo 0 L then
    limUnder (𝓝[>] (0:ℝ)) (fun h => ∫ y in Ioo (x-h) x, spatialRate γ (fun _ => 1) f h y)
  else 0

theorem atom_limit (hg : 1 < γ) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {w | Physical γ w}) (hb : Near L p ρ f)
    (hd : Continuous ψ) (hRH : s • (v-u) = flux γ v - flux γ u)
    (hx : x ∈ Ioo 0 L) (hu : u ∈ closedBall p ρ) (hv : v ∈ closedBall p ρ)
    (ht : SpatialTrace L f x u v) :
    Tendsto (fun h => ∫ y in Ioo (x-h) x, spatialRate γ ψ f h y) (𝓝[>] 0)
      (𝓝 (ψ x * (-s * (entropy γ v - entropy γ u)))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hl := atom_lower hg hr hk hb hd hRH hx hu hv ht _ (half_pos he)
  have hr' := atom_lower hg hr hk hb hd.neg hRH hx hu hv ht _ (half_pos he)
  simp only [Pi.neg_apply,neg_mul,integral_neg] at hr'
  filter_upwards [hl,hr'] with h hi hj
  rw [Real.dist_eq,abs_lt]
  dsimp only [spatialRate]
  constructor <;> linarith only [hi,hj,he]

theorem jumpGain_eq (hg : 1 < γ) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {w | Physical γ w}) (hb : Near L p ρ f)
    (hRH : s • (v-u) = flux γ v - flux γ u)
    (hx : x ∈ Ioo 0 L) (hu : u ∈ closedBall p ρ) (hv : v ∈ closedBall p ρ)
    (ht : SpatialTrace L f x u v) :
    jumpGain γ L f x = -s * (entropy γ v - entropy γ u) := by
  unfold jumpGain
  rw [ite_eq_left hx]
  simpa only [one_mul] using
    (atom_limit hg hr hk hb (continuous_const (y := (1:ℝ))) hRH hx hu hv ht).limUnder_eq

end Glass.JumpSign12

