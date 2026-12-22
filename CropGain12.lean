import Crop12
import PressureTV12
import Paper.Sections.Entropy

/-! Exact conversion of zero-based entropy and translation integrals
to an arbitrary open subrectangle, including the strong end slices. -/
noncomputable section
open Set MeasureTheory Real Glass.New12
namespace Glass.EntropyLocal12

variable {γ L T J a b S R C r ρ : ℝ} {U : Path} {p : State}

def RectTV (γ a b S R : ℝ) (U : Path) (J : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → h < R →
    (∫ t in Ioo a (a+S), ∫ x in Ioo b (b+R-h),
      |log (pressure γ (U t (x+h))) - log (pressure γ (U t x))|) ≤ h*J

theorem crop_difference (γ a b S R h : ℝ) (U : Path) :
    (∫ t, ∫ x, |log (pressure γ (crop U a b t (x+h))) -
      log (pressure γ (crop U a b t x))| ∂dx (R-h) ∂dx S) =
      ∫ t in Ioo a (a+S), ∫ x in Ioo b (b+R-h),
        |log (pressure γ (U t (x+h))) - log (pressure γ (U t x))| := by
  rw [← crop_integral a S]
  apply integral_congr_ae
  filter_upwards with t
  rw [show b+R-h = b+(R-h) by ring,← crop_integral b (R-h)]
  simp only [crop,add_assoc]

theorem crop_tv_iff : PressureTV γ R S (crop U a b) J ↔ RectTV γ a b S R U J := by
  unfold PressureTV RectTV
  simp only [crop_difference]

theorem crop_entropy (γ a b S R : ℝ) (U : Path) :
    (∫ x, entropy γ (crop U a b S x)-entropy γ (crop U a b 0 x) ∂dx R) =
      ∫ x in Ioo b (b+R), entropy γ (U (a+S) x)-entropy γ (U a x) := by
  rw [← crop_integral b R]
  simp only [crop,add_zero]

theorem crop_gain (hg : 1 < γ) (gain : LocalGain γ p r C)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+S ≤ T) (hl : b+R ≤ L)
    (hS : 0 < S) (hR : 0 < R) (hρ : 0 < ρ) (hr : ρ ≤ r) (hJ : 0 ≤ J)
    (hu : Admissible γ L T U) (hB : Budget L T p ρ U) (hv : RectTV γ a b S R U J) :
    (∫ x in Ioo b (b+R), entropy γ (U (a+S) x)-entropy γ (U a x)) ∈ Icc 0 (C*ρ^2*J) := by
  rw [← crop_entropy γ a b S R U]
  have hu' := crop_admissible ha hb ht hl hu
  have hB' := crop_budget ha hb ht hl hB
  refine ⟨integral_nonneg_of_ae ?_,gain R S ρ J hR hS hρ hr hJ _ hu' hB' (crop_tv_iff.mpr hv)⟩
  filter_upwards [entropy_monotone hg hS hu' hB'.1 (left_mem_Icc.mpr hS.le)
    (right_mem_Icc.mpr hS.le) hS.le] with x hx using sub_nonneg.mpr hx

end Glass.EntropyLocal12
