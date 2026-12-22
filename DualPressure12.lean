import SmoothDual12
import DualShift12
import ScalarPressure12
import CropGain12

/-! (3.10) on arbitrary open rectangles with the usual test-function
definition of the total variation of the distributional spatial
derivative. The bound is local in both space and time. -/
noncomputable section
open Set MeasureTheory Real Glass.New12
open scoped ContDiff

namespace Glass.EntropyLocal12
variable {γ L T J a b S R C r ρ : ℝ} {U : Path} {p : State}

def RectBound (a b S R : ℝ) (f : Test) (J : ℝ) : Prop :=
  ∀ φ : Test, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ cropRect a b S R → (∀ z, |φ z| ≤ 1) →
    |∫ z in cropRect a b S R, f z * fderiv ℝ φ z (0,1)| ≤ J

theorem crop_spatial (f : Test) :
    RectBound a b S R f J ↔ SpatialBound R S (fun z => f ((a,b)+z)) J := by
  constructor
  · intro hb φ hp hu
    obtain ⟨h₁,h₂,h₃⟩ := crop_test hp a b
    have hs := hb _ h₁ h₂ h₃ (fun _ => hu _)
    rw [← crop_rect_integral] at hs
    have he (z : ℝ × ℝ) : fderiv ℝ (cropTest a b φ) ((a,b)+z) = fderiv ℝ φ z := by
      unfold cropTest
      rw [fderiv_comp_add_right,add_comm (a,b) z,add_neg_cancel_right]
    simpa only [he] using hs
  intro hb φ hd hc hsup hu
  have hp : IsTest R S (fun z => φ ((a,b)+z)) := by
    refine ⟨hd.comp (contDiff_const.add contDiff_id),
      hc.comp_homeomorph (Homeomorph.addLeft (a,b)),?_⟩
    intro z hz
    have h := hsup (tsupport_comp_subset_preimage
      (f := fun z : ℝ × ℝ => (a,b)+z) φ (continuous_const.add continuous_id) hz)
    change (a+z.1 ∈ Ioo a (a+S) ∧ b+z.2 ∈ Ioo b (b+R)) at h
    simpa only [strip,mem_prod,mem_Ioo,lt_add_iff_pos_right,add_lt_add_iff_left] using h
  rw [← crop_rect_integral]
  simpa only [fderiv_comp_add_left] using hb _ hp (fun _ => hu _)

theorem pressure_of_spatial (hu : Admissible γ L T U)
    (hb : SpatialBound L T (logP γ U) J) : PressureTV γ L T U J := by
  intro h hh _
  let f := logP γ U
  have hf := logP_integrable hu
  have hi : IntegrableOn (fun z => f ((0,h)+z) - f z) (strip (L-h) T) :=
    (shifted_integrable hf (right_mem_Icc.mpr hh.le)).sub
      (hf.mono_set (Set.prod_mono (Subset.refl _) (Ioo_subset_Ioo le_rfl (sub_le_self L hh.le))))
  have he := smooth_dual hi (fun _ hp ht => spatial_pairing hf hb hh.le hp ht)
  have ha := difference_integrable hu hh.le
  rw [Measure.volume_eq_prod,strip] at ha
  simp only [f,logP,Prod.fst_add,Prod.snd_add,zero_add,add_comm h] at he
  rw [Measure.volume_eq_prod,strip,setIntegral_prod _ ha] at he
  exact he

theorem rect_of_spatial (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+S ≤ T) (hl : b+R ≤ L)
    (hu : Admissible γ L T U) (hv : RectBound a b S R (logP γ U) J) :
    RectTV γ a b S R U J :=
  crop_tv_iff.mp (pressure_of_spatial (crop_admissible ha hb ht hl hu) ((crop_spatial _).mp hv))

theorem crop_dual_gain (hg : 1 < γ) (gain : LocalGain γ p r C)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+S ≤ T) (hl : b+R ≤ L)
    (hS : 0 < S) (hR : 0 < R) (hρ : 0 < ρ) (hr : ρ ≤ r)
    (hu : Admissible γ L T U) (hB : Budget L T p ρ U)
    (hv : RectBound a b S R (logP γ U) J) :
    (∫ x in Ioo b (b+R), entropy γ (U (a+S) x)-entropy γ (U a x)) ∈ Icc 0 (C*ρ^2*J) := by
  have hJ : 0 ≤ J := (abs_nonneg _).trans (hv 0 contDiff_zero_fun
    HasCompactSupport.zero (by simp) (fun _ => by simp))
  exact crop_gain hg gain ha hb ht hl hS hR hρ hr hJ hu hB (rect_of_spatial ha hb ht hl hu hv)

end Glass.EntropyLocal12
