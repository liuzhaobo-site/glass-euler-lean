import Next.SlicePairs

/-! §8.4. Relabelling the current state preserves the spatial profile,
including the branch defined away from a solution. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ) (Z : Fin L → ℝ) (Y : ν → ℝ)
    (S : Finset κ) (t : ℝ) (v : SliceState L κ ν) (π : Equiv.Perm (Fin L))
    (hp : ∀ i j, groupWeight H₀ w (Z ∘ π) t i j = groupWeight H₀ w Z t (π i) (π j))

omit [Fintype κ] [Fintype ν] in
theorem swap_q (i : Labels (Fin L) κ ν) :
    sliceQ φ w Y (swapState π v) i = sliceQ φ w Y v (swapLabel κ ν π i) := by
  rcases i with (l|i)|r <;> rfl

include hp
omit [Fintype κ] [Fintype ν] in
theorem swap_generator (i : Labels (Fin L) κ ν) :
    sliceField γ H₀ w (Z ∘ π) S t (swapState π v) i =
      sliceField γ H₀ w Z S t v (swapLabel κ ν π i) := by
  rcases i with (l|i)|r
  · apply congrArg (shockField γ (-1))
    change blendMass (groupWeight H₀ w (Z ∘ π) t)
      (fun j => max (v.2.1 (la (π j))) 0) l =
      blendMass (groupWeight H₀ w Z t) (fun j => max (v.2.1 (la j)) 0) (π l)
    simp only [blendMass,hp]
    exact Equiv.sum_comp π (fun j => groupWeight H₀ w Z t (π l) j * max (v.2.1 (la j)) 0)
  · rfl
  · rfl

theorem swap_sliceR : sliceR γ H₀ φ w (Z ∘ π) Y S t (swapState π v) =
    sliceR γ H₀ φ w Z Y S t v := by
  funext x
  unfold sliceR mixR
  simp only [swap_q φ w Y v π,swap_generator γ H₀ w Z S t v π hp]
  exact Equiv.sum_comp (swapLabel κ ν π)
    (fun i => sliceQ φ w Y v i x • sliceField γ H₀ w Z S t v i)

theorem swap_profile : sliceProfile γ H₀ φ w (Z ∘ π) Y S t (swapState π v) =
    sliceProfile γ H₀ φ w Z Y S t v := by
  unfold sliceProfile
  rw [swap_sliceR γ H₀ φ w Z Y S t v π hp]
  rfl

theorem swap_correction (E : Set ℝ) :
    speedCorrection γ (sliceQ φ w Y (swapState π v))
      (sliceField γ H₀ w (Z ∘ π) S t (swapState π v)) E =
    speedCorrection γ (sliceQ φ w Y v) (sliceField γ H₀ w Z S t v) E := by
  simp only [speedCorrection,transverseLabels,Finset.sum_filter,
    swap_q φ w Y v π,swap_generator γ H₀ w Z S t v π hp]
  congr 1
  funext x
  exact Equiv.sum_comp (swapLabel κ ν π) (fun i =>
    if columnQ γ (sliceField γ H₀ w Z S t v i) ≤ 0 then
      sliceQ φ w Y v i x * soundRate γ (sliceField γ H₀ w Z S t v i) else 0)

end Glass.LeafTable
