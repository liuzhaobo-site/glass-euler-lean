import Paper.Sections.DyadicHit
import Paper.Sections.AcousticMotion

/-! §§8.5–9.1. Locate the principal leaves on the mesh and restrict the
designated overlap to its open cell. -/
noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace Glass

variable {H t s x y w r : ℝ} {X Y φ : ℝ → ℝ} {K L : ℝ≥0}

/-- Both orientations give the same bound on the quantity traced
through compensator charges and ordinary launches. -/
theorem principal_window (hl : LipschitzOnWith K X (Icc 0 H))
    (hv : AcousticBand H (-1) X ∨ AcousticBand H 1 X)
    (ht : t ∈ Icc 0 H) (hy : y ∈ Icc (-1:ℝ) 2) (he : X t = y)
    (hw : |t-H/2| ≤ 200) (hs : s ∈ Icc 0 H) (hx : x ∈ Icc (-1:ℝ) 2)
    (hd : |x-X s| ≤ 1) :
    |s-H/2| ≤ 210 ∧ |x+s/2-H/4| ≤ 107 := by
  have hnear : |X s-X t| ≤ 4 := by
    rw [he,abs_le]
    obtain ⟨h₁,h₂⟩ := abs_le.mp hd
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have htime : |s-t| ≤ 8 := by
    rw [abs_le] at hnear ⊢
    rcases le_total s t with h|h
    · rcases hv with hv|hv
      · constructor <;> linarith [(acoustic_secants hl hv hs ht h).1]
      · constructor <;> linarith [(acoustic_secants hl hv hs ht h).2]
    · rcases hv with hv|hv
      · constructor <;> linarith [(acoustic_secants hl hv ht hs h).1]
      · constructor <;> linarith [(acoustic_secants hl hv ht hs h).2]
  rw [abs_le] at hw htime
  constructor <;> rw [abs_le] <;> constructor <;> linarith [hx.1,hx.2]

theorem principal_leaf_window (hφ : IsLeafKernel φ) (hr : 0 < r) (hrw : r ≤ w)
    (hw : w ≤ 1) (hl : LipschitzOnWith K X (Icc 0 H))
    (hv : AcousticBand H (-1) X ∨ AcousticBand H 1 X)
    (ht : t ∈ Icc 0 H) (hy : y ∈ Icc (-1:ℝ) 2) (he : X t = y)
    (htime : |t-H/2| ≤ 200) (hs : s ∈ Icc 0 H) (hx : x ∈ Icc (-1:ℝ) 2)
    (hn : leafShape φ r (x-X s) ≠ 0) :
    |s-H/2| ≤ 210 ∧ |x+s/2-H/4| ≤ 107 := by
  have hd : |x-X s| < r := lt_of_not_ge fun h => hn (leafShape_zero hφ hr h)
  exact principal_window hl hv ht hy he htime hs hx (hd.le.trans (hrw.trans hw))

/-- A nonzero product of the two translated kernels is confined in
both space and time, with room to spare at the cell boundary. -/
theorem principal_overlap_cell (hφ : IsLeafKernel φ) (hw : 0 < w) (hw' : w ≤ 1/4)
    (hl : LipschitzOnWith K X (Icc 0 H)) (hr : LipschitzOnWith L Y (Icc 0 H))
    (ha : AcousticBand H (-1) X) (hd : AcousticBand H 1 Y)
    (ht : t ∈ Icc 0 H) (he : X t = y) (hy : Y t = y) (hs : s ∈ Icc 0 H)
    (hn : leafShape φ (w^5) (x-X s) * leafShape φ (w^5) (x-Y s) ≠ 0) :
    |x-y| < w/2 ∧ |s-t| < 2*w^5 := by
  have hx : MonotoneOn X (Icc 0 H) := by
    intro u hu v hv huv
    linarith [(acoustic_secants hl ha hu hv huv).1]
  have hY : AntitoneOn Y (Icc 0 H) := by
    intro u hu v hv huv
    linarith [(acoustic_secants hr hd hu hv huv).2]
  have hgap (u) (hu : u ∈ Icc 0 H) (v) (hv : v ∈ Icc 0 H) (huv : u ≤ v) :
      1*(v-u) ≤ (X v-Y v)-(X u-Y u) := by
    linarith [(acoustic_secants hl ha hu hv huv).1,(acoustic_secants hr hd hu hv huv).2]
  have hw5 := pow_pos hw 5
  have hw2 : w^5 ≤ w/2 := by
    apply (pow_le_pow_of_le_one hw.le (by linarith : w ≤ 1) (by decide : 2 ≤ 5)).trans
    nlinarith
  have hloc := designated_location hφ hw5 hw5 hx hY ht he hy hs hn
  have hwin := designated_window hφ hw5 hw5 one_pos hgap ht (he.trans hy.symm) hs hn
  rw [max_self] at hloc
  rw [div_one,← two_mul] at hwin
  exact ⟨hloc.trans_le hw2,hwin⟩

/-- At a fixed point the full lower bound survives integration over
the assigned cell alone. The endpoints needed for a complete crossing
follow from the dyadic motion estimate. -/
theorem dyadic_principal_overlap {j : ℕ}
    (hφ : IsLeafKernel φ) (hw : 0 < w) (hw' : w ≤ 1/4)
    (hl : LipschitzOnWith K X (Icc 0 H)) (hr : LipschitzOnWith L Y (Icc 0 H))
    (ha : AcousticBand H (-1) X) (hd : AcousticBand H 1 Y)
    (hH : 512 ≤ H) (hy : y ∈ Icc (-1:ℝ) 2)
    (h₀ : Y 0 = dyadic H j y) (he : ∀ z ∈ Icc 0 H, |Y z-Y 0+z| ≤ 1)
    (ht : t ∈ Icc 0 H) (hp : Y t = y) (hf : hitUpdate X t y = X 0) :
    (1:ℝ)/3 ≤ ∫ s in (0:ℝ)..H, ∫ x in Ioo (y-w/2) (y+w/2),
      leafShape φ (w^5) (x-X s) * leafShape φ (w^5) (x-Y s) := by
  obtain ⟨_,hfinal,hwindow⟩ := dyadic_crossing_window hH hy h₀ he
  have hi : w ≤ t := by linarith [(abs_le.mp (hwindow t ht hp)).1]
  refine (principal_overlap hφ hl hr ha hd ht hw (by linarith) hi hf hp
    (by linarith)).trans_eq ?_
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by linarith : 0 ≤ H)]
  intro s hs
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  by_contra hn
  have h := (principal_overlap_cell hφ hw hw' hl hr ha hd ht (hitUpdate_fixed.mp hf) hp hs hn).1
  exact hx ⟨by linarith [(abs_lt.mp h).1],by linarith [(abs_lt.mp h).2]⟩

end Glass
