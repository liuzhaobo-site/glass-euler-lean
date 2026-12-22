import Paper.Sections.AcousticMotion
import Paper.Sections.Designated

/-! In §9.2 the condition Y(H) ≤ c-w ensures the assigned crossing is over. -/
noncomputable section
open Set MeasureTheory Real
open scoped NNReal
namespace Glass
variable {φ X Y : ℝ → ℝ} {H w c τ : ℝ} {K L : ℝ≥0}

theorem principal_passage (hx : LipschitzOnWith K X (Icc 0 H))
    (hy : LipschitzOnWith L Y (Icc 0 H))
    (ha : AcousticBand H (-1) X) (hd : AcousticBand H 1 Y)
    (ht : τ ∈ Icc 0 H) (hw : 0 < w) (hw' : w ≤ 1/2) (hi : w ≤ τ)
    (hf : hitUpdate X τ c = X 0) (hp : Y τ = c) (he : Y H ≤ c-w) :
    MonotoneOn X (Icc 0 H) ∧ StrictAntiOn Y (Icc 0 H) ∧
    X 0-Y 0 ≤ -(w^5+w^5) ∧ w^5+w^5 ≤ X H-Y H ∧ max (w^5) (w^5) ≤ w/2 := by
  have hH := ht.1.trans ht.2
  have hxm : MonotoneOn X (Icc 0 H) := by
    intro a h₁ b h₂ hab
    linarith [(acoustic_secants hx ha h₁ h₂ hab).1]
  have hym : StrictAntiOn Y (Icc 0 H) := by
    intro a h₁ b h₂ hab
    linarith [(acoustic_secants hy hd h₁ h₂ hab.le).2]
  have hs : w^5 ≤ w/2 := calc
    _ ≤ w^2 := pow_le_pow_of_le_one hw.le (by linarith) (by decide)
    _ ≤ _ := by nlinarith
  rw [hitUpdate_fixed] at hf
  refine ⟨hxm,hym,?_,?_,by rwa [max_self]⟩
  · linarith [(acoustic_secants hx ha (left_mem_Icc.mpr hH) ht ht.1).1,
      (acoustic_secants hy hd (left_mem_Icc.mpr hH) ht ht.1).2]
  · linarith [hxm ht (right_mem_Icc.mpr hH) ht.2]

theorem principal_overlap (hφ : IsLeafKernel φ) (hx : LipschitzOnWith K X (Icc 0 H))
    (hy : LipschitzOnWith L Y (Icc 0 H))
    (ha : AcousticBand H (-1) X) (hd : AcousticBand H 1 Y)
    (ht : τ ∈ Icc 0 H) (hw : 0 < w) (hw' : w ≤ 1/2) (hi : w ≤ τ)
    (hf : hitUpdate X τ c = X 0) (hp : Y τ = c) (he : Y H ≤ c-w) :
    (1:ℝ)/3 ≤ ∫ t in (0:ℝ)..H, ∫ x : ℝ, leafShape φ (w^5) (x-X t) *
      leafShape φ (w^5) (x-Y t) := by
  have hH := ht.1.trans ht.2
  obtain ⟨_,_,hl,hu,_⟩ := principal_passage hx hy ha hd ht hw hw' hi hf hp he
  have hsub : uIcc 0 H ⊆ Icc 0 H := by rw [uIcc_of_le hH]
  exact (designated_crossing hφ hH (pow_pos hw 5) (pow_pos hw 5)
    (hx.mono hsub).absolutelyContinuousOnInterval (hy.mono hsub).absolutelyContinuousOnInterval
    (acoustic_relative ha hd) hl hu).2

end Glass

