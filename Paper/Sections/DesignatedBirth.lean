import Paper.Sections.Designated
import Paper.Sections.DesignatedRow

/-! Integrate the first row of (7.6) over the designated cell and time.
B is the total stationary source in that cell, including other crossings. -/
noncomputable section
open Set MeasureTheory Real
namespace Glass

variable {γ h A e u v H r s w c τ : ℝ} {φ X Y ma md B : ℝ → ℝ}

/-- u and v refer to the initial target and principal wave masses.
Only the region of actual overlap requires a crossing equation. -/
structure CellCrossing (γ h A e u v H r s w c τ : ℝ) (φ X Y ma md B : ℝ → ℝ) : Prop where
  time : τ ∈ Icc 0 H
  xpos : X τ = c
  ypos : Y τ = c
  xdir : MonotoneOn X (Icc 0 H)
  ydir : AntitoneOn Y (Icc 0 H)
  xac : AbsolutelyContinuousOnInterval X 0 H
  yac : AbsolutelyContinuousOnInterval Y 0 H
  speed : ∀ᵐ t ∂volume.restrict (Ioo 0 H), deriv (fun z => X z - Y z) t ≤ 3
  start : X 0 - Y 0 ≤ -(r+s)
  finish : r+s ≤ X H - Y H
  radius : max r s ≤ w/2
  source : ∀ᵐ t ∂volume.restrict (Icc 0 H), e*u ≤ ma t ∧ e*v ≤ md t ∧ md t ≤ 1/2 ∧
    ∃ F : ℝ → ℝ, Integrable F ∧ (∫ x, F x) ≤ B t ∧
      ∀ᵐ x, 0 ≤ F x ∧ (|x-c| < w/2 → leafShape φ r (x-X t)*leafShape φ s (x-Y t) ≠ 0 →
        DesignatedRow γ h A (ma t) (md t) (leafShape φ r (x-X t)) (leafShape φ s (x-Y t)) (F x))

theorem designated_birth (hg : 1 < γ) (hh : 0 < h) (hA : 0 < A) (he : 0 < e)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hφ : IsLeafKernel φ) (hr : 0 < r) (hs : 0 < s)
    (hc : CellCrossing γ h A e u v H r s w c τ φ X Y ma md B)
    (hb : IntervalIntegrable B volume 0 H) :
    birthCoeff γ h A e * v^3 * u * (1/3) ≤ ∫ t in (0:ℝ)..H, B t := by
  have hH := hc.time.1.trans hc.time.2
  obtain ⟨hi,hl⟩ := designated_crossing hφ hH hr hs hc.xac hc.yac hc.speed hc.start hc.finish
  have := birthCoeff_pos hg hh hA he
  apply (mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ birthCoeff γ h A e * v^3 * u)).trans
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_ae_restrict hH (hi.const_mul _) hb
  filter_upwards [hc.source,ae_restrict_mem measurableSet_Icc] with t ht htime
  obtain ⟨ha,hd,hm,F,hF,hB,hrow⟩ := ht
  apply le_trans _ hB
  apply designated_space (X := X t) (Y := Y t) hg hA he hu hv ha hd hm hφ hr hs hF
  filter_upwards [hrow] with x hx
  exact ⟨hx.1,fun hn => hx.2 ((designated_location hφ hr hs hc.xdir hc.ydir hc.time
    hc.xpos hc.ypos htime hn).trans_le hc.radius) hn⟩

end Glass

