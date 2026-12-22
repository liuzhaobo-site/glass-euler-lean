import Paper.Defs.Euler
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Time reflection on an Euler space-time strip. The temporal part of a
weak integral changes sign while its spatial part is unchanged. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace Glass

def mirror (T : ℝ) (z : ℝ × ℝ) := (T - z.1, z.2)

@[simp] theorem mirror_mirror (T : ℝ) (z : ℝ × ℝ) : mirror T (mirror T z) = z := by
  simp [mirror]

def mirrorHomeomorph (T : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := mirror T
  invFun := mirror T
  left_inv := mirror_mirror T
  right_inv := mirror_mirror T
  continuous_toFun := (continuous_const.sub continuous_fst).prodMk continuous_snd
  continuous_invFun := (continuous_const.sub continuous_fst).prodMk continuous_snd

theorem mirror_preimage (L T : ℝ) : mirror T ⁻¹' strip L T = strip L T := by
  ext z
  simp only [mem_preimage, strip, mem_prod, mirror, mem_Ioo]
  exact and_congr (by constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith) Iff.rfl

theorem mirror_preserving (L T : ℝ) :
    MeasurePreserving (mirror T) (volume.restrict (strip L T))
      (volume.restrict (strip L T)) := by
  have h : MeasurePreserving (mirror T) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (volume.measurePreserving_sub_left T).prod (MeasurePreserving.id volume)
  have h' := h.restrict_preimage (show MeasurableSet (strip L T) from
    measurableSet_Ioo.prod measurableSet_Ioo)
  rwa [mirror_preimage] at h'

variable {L T : ℝ} {φ : Test}

theorem mirror_test (hφ : IsTest L T φ) : IsTest L T (φ ∘ mirror T) := by
  have hs : ContDiff ℝ ∞ (mirror T) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  refine ⟨hφ.1.comp hs,hφ.2.1.comp_homeomorph (mirrorHomeomorph T),?_⟩
  rw [← mirror_preimage L T]
  exact (tsupport_comp_subset_preimage φ hs.continuous).trans (preimage_mono hφ.2.2)

theorem mirror_fderiv (hφ : IsTest L T φ) (z v : ℝ × ℝ) :
    fderiv ℝ (φ ∘ mirror T) z v = fderiv ℝ φ (mirror T z) (-v.1,v.2) := by
  have hd : HasFDerivAt (mirror T) ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    (hasFDerivAt_fst.const_sub T).prodMk hasFDerivAt_snd
  rw [((hφ.1.differentiable (by simp) (mirror T z)).hasFDerivAt.comp z hd).fderiv]
  rfl

theorem mirror_time (hφ : IsTest L T φ) (z : ℝ × ℝ) :
    fderiv ℝ (φ ∘ mirror T) z (1,0) = -fderiv ℝ φ (mirror T z) (1,0) := by
  rw [mirror_fderiv hφ, ← map_neg]
  simp

theorem mirror_space (hφ : IsTest L T φ) (z : ℝ × ℝ) :
    fderiv ℝ (φ ∘ mirror T) z (0,1) = fderiv ℝ φ (mirror T z) (0,1) := by
  rw [mirror_fderiv hφ]
  simp

theorem weak_mirror (U : Path) (E Q : State → ℝ) (hφ : IsTest L T φ) :
    weak L T (fun t => U (T-t)) E Q φ =
      weak L T U (fun u => -E u) Q (φ ∘ mirror T) := by
  have he : MeasurableEmbedding (mirror T) :=
    (mirrorHomeomorph T).isClosedEmbedding.measurableEmbedding
  unfold weak
  conv_lhs => rw [← (mirror_preserving L T).integral_comp he]
  simp only [mirror_time hφ, mirror_space hφ, neg_mul_neg, mirror, sub_sub_cancel]

end Glass
