import Next.GasFromLabels
import Paper.Sections.Characteristics

open Real
namespace Glass.Tilt

theorem initial_gas {γ a b : ℝ} (hg : 1 < γ) {S q v : ℝ → ℝ}
    {z : Bool → Plane → ℝ}
    (hz : ∀ i x, z i (0,x) = zInvariant γ (orientation i) (q x) (v x) (S x)) (x : ℝ) :
    let p : Plane := (b-a*x,x)
    gasState γ (localQ γ a b S z p) (localV a b z p) (S p.2) =
      gasState γ (q x) (v x) (S x) := by
  have h : localTilt a b (b-a*x,x) = (0,x) := by simp [localTilt]
  obtain ⟨_,h₁,h₂⟩ := gap_inverse hg (q x) (v x) (S x)
  dsimp only [localQ,localV]
  rw [h,hz,hz]
  change gasState γ
    (gapPressure γ (S x) (zInvariant γ 1 (q x) (v x) (S x))
      (zInvariant γ (-1) (q x) (v x) (S x)))
    (gapSpeed (zInvariant γ 1 (q x) (v x) (S x)) (zInvariant γ (-1) (q x) (v x) (S x)))
    (S x) = _
  rw [h₁,h₂]

end Glass.Tilt

