import Next.SwapProfile
import Next.SwapPrior

/-! §8.4. Covariance of the centre velocities and invariance of their flux. -/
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
private theorem vel_perm {a a' : Fin L → ℝ} {d d' : κ → ℝ}
    {i : Labels (Fin L) κ ν} (ha : ∀ l, a' l = a (π l)) (hd : d' = d) :
    Sum.elim (Sum.elim a' d') (fun _ => (0:ℝ)) i =
      Sum.elim (Sum.elim a d) (fun _ => (0:ℝ)) (swapLabel κ ν π i) := by
  rcases i with (l|i)|r
  · exact ha l
  · exact congrFun hd i
  · rfl

include hp

theorem swap_left (P : CutPattern L) (l : Fin L) :
    leftVelocity γ H₀ φ w (Z ∘ π) Y S (fun i j => P (π i) (π j)) t (swapState π v) l =
    leftVelocity γ H₀ φ w Z Y S P t v (π l) := by
  have he : (swapState π v).1.1 = v.1.1 ∘ π := rfl
  have hm : (fun i => (swapState π v).2.1 (la i)) = (fun i => v.2.1 (la i)) ∘ π := rfl
  unfold leftVelocity sliceSpeed priorCost
  rw [he,hm,swap_leftEdge,swap_blockMass,swap_prior,
    swap_correction γ H₀ φ w Z Y S t v π hp,swap_profile γ H₀ φ w Z Y S t v π hp]

theorem swap_right (τ : κ → ℝ) (a : ℝ) :
    rightVelocity γ H₀ φ w (Z ∘ π) Y S τ a t (swapState π v) =
    rightVelocity γ H₀ φ w Z Y S τ a t v := by
  funext i
  simp only [rightVelocity,sliceSpeed,swapState_d,swapState_ld,
    swap_profile γ H₀ φ w Z Y S t v π hp]

theorem swap_velocity (τ : κ → ℝ) (a : ℝ) (P : CutPattern L) (i : Labels (Fin L) κ ν) :
    sliceVelocity γ H₀ φ w (Z ∘ π) Y S τ a (fun i j => P (π i) (π j)) t (swapState π v) i =
    sliceVelocity γ H₀ φ w Z Y S τ a P t v (swapLabel κ ν π i) := by
  exact vel_perm π (swap_left γ H₀ φ w Z Y S t v π hp P)
    (swap_right γ H₀ φ w Z Y S t v π hp τ a)

theorem swap_phi (τ : κ → ℝ) (a : ℝ) (P : CutPattern L) :
    slicePhi γ H₀ φ w (Z ∘ π) Y S τ a (fun i j => P (π i) (π j)) t (swapState π v) =
    slicePhi γ H₀ φ w Z Y S τ a P t v := by
  funext x
  simp only [slicePhi,mixPhi,swap_q φ w Y v π,swap_velocity γ H₀ φ w Z Y S t v π hp,
    swap_generator γ H₀ w Z S t v π hp]
  exact Equiv.sum_comp (swapLabel κ ν π) (fun i =>
    (sliceVelocity γ H₀ φ w Z Y S τ a P t v i * sliceQ φ w Y v i x) •
      sliceField γ H₀ w Z S t v i)

theorem swap_flux (τ : κ → ℝ) (a : ℝ) (P : CutPattern L) :
    sliceFlux γ H₀ φ w (Z ∘ π) Y S τ a (fun i j => P (π i) (π j)) t (swapState π v) =
    sliceFlux γ H₀ φ w Z Y S τ a P t v := by
  unfold sliceFlux
  rw [swap_profile γ H₀ φ w Z Y S t v π hp,swap_phi γ H₀ φ w Z Y S t v π hp]

end Glass.LeafTable
