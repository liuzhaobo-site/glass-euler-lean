import Paper.Sections.LeafShape
import Paper.Sections.SlowPass
import Paper.Sections.OverlapDensity

/-! §§9.1–9.2. A complete crossing of two principal leaf shapes.
The widths may differ, and no symmetry of the profile is needed. -/
noncomputable section
open Set MeasureTheory
namespace Glass

variable {φ X Y : ℝ → ℝ} {H r s : ℝ}

theorem leaf_overlap_zero (hφ : IsLeafKernel φ) (hr : 0 < r) (hs : 0 < s)
    (d : ℝ) (hd : r+s ≤ |d|) :
    overlapDensity (leafShape φ s) (leafShape φ r) d = 0 := by
  have h (x : ℝ) : leafShape φ s x * leafShape φ r (x-d) = 0 := by
    rcases le_or_gt s |x| with hx|hx
    · rw [leafShape_zero hφ hs hx,zero_mul]
    have ht : |d| ≤ |x| + |x-d| := by
      rw [abs_sub_comm x d]
      simpa using abs_sub_le x 0 (x-d)
    rw [leafShape_zero hφ hr (show r ≤ |x-d| by linarith),mul_zero]
  simp only [overlapDensity,h,integral_zero]

theorem designated_crossing (hφ : IsLeafKernel φ) (hH : 0 ≤ H) (hr : 0 < r) (hs : 0 < s)
    (hx : AbsolutelyContinuousOnInterval X 0 H) (hy : AbsolutelyContinuousOnInterval Y 0 H)
    (hv : ∀ᵐ t ∂volume.restrict (Ioo 0 H), deriv (fun u => X u - Y u) t ≤ 3)
    (h₀ : X 0 - Y 0 ≤ -(r+s)) (h₁ : r+s ≤ X H - Y H) :
    IntervalIntegrable (fun t => ∫ x : ℝ, leafShape φ r (x-X t) * leafShape φ s (x-Y t))
      volume 0 H ∧
    (1:ℝ)/3 ≤ ∫ t in (0:ℝ)..H, ∫ x : ℝ, leafShape φ r (x-X t) * leafShape φ s (x-Y t) := by
  have he (t : ℝ) :
      (∫ x : ℝ, leafShape φ r (x-X t) * leafShape φ s (x-Y t)) =
        overlapDensity (leafShape φ s) (leafShape φ r) (X t-Y t) := by
    rw [← overlapDensity_translate]
    apply integral_congr_ae
    exact ae_of_all _ fun _ => mul_comm _ _
  have hc := overlapDensity_continuous (leafShape_smooth hφ s).continuous (leafShape_compact hφ hs)
    (leafShape_smooth hφ r).continuous (leafShape_compact hφ hr)
  have hi := overlapDensity_integral (leafShape_smooth hφ s).continuous (leafShape_compact hφ hs)
    (leafShape_smooth hφ r).continuous (leafShape_compact hφ hr)
    (leafShape_integral hφ hs) (leafShape_integral hφ hr)
  have ha : AbsolutelyContinuousOnInterval (fun u => X u - Y u) 0 H := hx.sub hy
  simp_rw [he]
  refine ⟨(hc.comp_continuousOn ha.continuousOn).intervalIntegrable,?_⟩
  rw [intervalIntegral.integral_of_le hH,integral_Ioc_eq_integral_Ioo]
  exact slow_pass_ac hH (add_pos hr hs) (by norm_num) hc
    (overlapDensity_nonneg (leafShape_nonneg hφ hs) (leafShape_nonneg hφ hr)) hi
    (leaf_overlap_zero hφ hr hs) ha hv h₀ h₁

/-- Oppositely moving centres meeting at y confine every nonzero overlap
to the open interval of radius max r s about y. -/
theorem designated_location (hφ : IsLeafKernel φ) (hr : 0 < r) (hs : 0 < s)
    (hx : MonotoneOn X (Icc 0 H)) (hy : AntitoneOn Y (Icc 0 H))
    {τ y t x : ℝ} (hτ : τ ∈ Icc 0 H) (h₁ : X τ = y) (h₂ : Y τ = y)
    (ht : t ∈ Icc 0 H) (hn : leafShape φ r (x-X t) * leafShape φ s (x-Y t) ≠ 0) :
    |x-y| < max r s := by
  have hl := abs_lt.mp (show |x-X t| < r from
    lt_of_not_ge fun h => hn (mul_eq_zero_of_left (leafShape_zero hφ hr h) _))
  have hu := abs_lt.mp (show |x-Y t| < s from
    lt_of_not_ge fun h => hn (mul_eq_zero_of_right _ (leafShape_zero hφ hs h)))
  have hr' := le_max_left r s
  have hs' := le_max_right r s
  rcases le_total t τ with hh|hh
  · exact abs_lt.mpr ⟨by linarith [hu.1,hy ht hτ hh],by linarith [hl.2,hx ht hτ hh]⟩
  · exact abs_lt.mpr ⟨by linarith [hl.1,hx hτ ht hh],by linarith [hu.2,hy hτ ht hh]⟩

/-- An increasing relative separation with lower secant speed g gives
a corresponding time window around the meeting. -/
theorem designated_window (hφ : IsLeafKernel φ) (hr : 0 < r) (hs : 0 < s)
    {g τ t x : ℝ} (hg : 0 < g)
    (hgap : ∀ a ∈ Icc 0 H, ∀ b ∈ Icc 0 H, a ≤ b →
      g*(b-a) ≤ (X b-Y b) - (X a-Y a))
    (hτ : τ ∈ Icc 0 H) (he : X τ = Y τ) (ht : t ∈ Icc 0 H)
    (hn : leafShape φ r (x-X t) * leafShape φ s (x-Y t) ≠ 0) :
    |t-τ| < (r+s)/g := by
  have hl := abs_lt.mp (show |x-X t| < r from
    lt_of_not_ge fun h => hn (mul_eq_zero_of_left (leafShape_zero hφ hr h) _))
  have hu := abs_lt.mp (show |x-Y t| < s from
    lt_of_not_ge fun h => hn (mul_eq_zero_of_right _ (leafShape_zero hφ hs h)))
  rw [lt_div_iff₀ hg,mul_comm]
  rcases le_total t τ with hh|hh
  · rw [abs_of_nonpos (sub_nonpos.mpr hh)]
    linarith [hgap t ht τ hτ hh,hl.2,hu.1]
  · rw [abs_of_nonneg (sub_nonneg.mpr hh)]
    linarith [hgap τ hτ t ht hh,hl.1,hu.2]

end Glass
