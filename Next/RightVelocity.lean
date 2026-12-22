import Next.SpeedRange

/-! §§7.2,8.1. The d-family velocity on a whole launch step uses
a fixed active set. In particular the left limit at a launch need not
be the velocity on the following step. -/
noncomputable section
open Set Metric Real MeasureTheory
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {γ w r δ C K D : ℝ} {φ H₀ : ℝ → ℝ}
    {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]

def rightVelocity (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ) (Z : Fin L → ℝ) (Y : ν → ℝ)
    (S : Finset κ) (τ : κ → ℝ) (a t : ℝ) (v : SliceState L κ ν) (i : κ) :=
  if i ∈ S then
    sliceSpeed γ H₀ φ w Z Y S t v (-1) (v.1.2 i - w^5) (max (v.2.1 (ld i)) 0) 0
  else if a < τ i then -1 else
    sliceSpeed γ H₀ φ w Z Y S t v (-1) (v.1.2 i) 0 0

theorem rightVelocity_principal (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ) (Z : Fin L → ℝ)
    (Y : ν → ℝ) {S : Finset κ} (τ : κ → ℝ) (a t : ℝ) (v : SliceState L κ ν) {i : κ}
    (hi : i ∈ S) :
    let u := sliceProfile γ H₀ φ w Z Y S t v (v.1.2 i - w^5)
    rightVelocity γ H₀ φ w Z Y S τ a t v i =
      -acousticC γ (log (pressure γ u)) (entropy γ u) * chi γ (-(max (v.2.1 (ld i)) 0)) := by
  simp [rightVelocity,hi,sliceSpeed,acousticVelocity_eq]

theorem rightVelocity_ordinary (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ) (Z : Fin L → ℝ)
    (Y : ν → ℝ) {S : Finset κ} {τ : κ → ℝ} {a : ℝ} (t : ℝ) (v : SliceState L κ ν)
    {i : κ} (hi : i ∉ S) (ha : τ i ≤ a) :
    let u := sliceProfile γ H₀ φ w Z Y S t v (v.1.2 i)
    rightVelocity γ H₀ φ w Z Y S τ a t v i =
      -acousticC γ (log (pressure γ u)) (entropy γ u) := by
  simp [rightVelocity,hi,not_lt.mpr ha,sliceSpeed,acousticVelocity_eq]

theorem balance_le_total (v : SliceState L κ ν) (i : Labels (Fin L) κ ν) :
    max (v.2.1 i) 0 ≤ positiveTotal v.2.1 :=
  Finset.single_le_sum (f := fun j => max (v.2.1 j) 0)
    (fun _ _ => le_max_right _ _) (Finset.mem_univ i)

theorem SpeedRange.right (h : SpeedRange γ r δ C K D) (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ) (a t : ℝ)
    (v : SliceState L κ ν) (hv : positiveTotal v.2.1 ≤ δ)
    (hm : v.2.2 ∈ closedBall (stateMatrix γ (reference γ)) r) (i : κ) :
    |rightVelocity γ H₀ φ w Z Y S τ a t v i + 1| < 1/2 := by
  have hz : |(0:ℝ)| ≤ δ := by simpa using h.mass.le
  have hs := h.speed hg hc hφ hw Z Y S t v hv hm (Or.inl rfl)
  rw [← sub_neg_eq_add,rightVelocity]
  split
  · exact hs _ _ _ (by rw [abs_of_nonneg (le_max_right _ _)]; exact (balance_le_total _ _).trans hv) hz
  split
  · norm_num
  · exact hs _ _ _ hz hz

end Glass.LeafTable

