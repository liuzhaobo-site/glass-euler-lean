import Next.PairDilation

open MeasureTheory
open scoped ENNReal
namespace Glass

/-- Restrict attention to unit spatial coordinates, retaining physical time. -/
noncomputable def windowPath (L : ℝ) (U : Path) : Path := fun t x => U t (L*x)

variable {L : ℝ}

private theorem window_coord (L x : ℝ) : x/L⁻¹ = L*x := by
  rw [div_inv_eq_mul, mul_comm]

theorem window_near {ρ : ℝ} (hL : 0 < L) {p : State} {U : Path}
    (h : Near L p ρ (U 0)) : Near 1 p ρ (windowPath L U 0) := by
  unfold windowPath
  simpa only [inv_mul_cancel₀ hL.ne', window_coord] using
    scale_near (inv_pos.mpr hL) h

theorem window_state (hL : 0 < L) (p : State) (U : Path) :
    eLpNorm (fun y => windowPath L U 0 y - p) ∞ (dx 1) + tv 1 (windowPath L U 0) =
      eLpNorm (fun y => U 0 y - p) ∞ (dx L) + tv L (U 0) := by
  unfold windowPath
  simpa only [inv_mul_cancel₀ hL.ne', window_coord] using
    congrArg₂ (· + ·) (scale_amplitude (L := L) (inv_pos.mpr hL) p (U 0))
      (scale_tv (L := L) (inv_pos.mpr hL) (U 0))

theorem window_pair (hL : 0 < L) (γ : ℝ) (p : State) (U : Path) (t : ℝ) :
    let u := fun y => p2 γ (windowPath L U t y) - p2 γ p
    let v := fun y => p2 γ (U t y) - p2 γ p
    eLpNorm u ∞ (dx 1) + tv2 1 u = eLpNorm v ∞ (dx L) + tv2 L v := by
  simpa only [windowPath, mul_div_cancel₀ _ hL.ne'] using
    (pair_dilation hL γ p (windowPath L U t)).symm

end Glass
