import Next.SlicePairs
import Paper.Sections.CutCoordinate
import Paper.Sections.SystemControl

/-! §7.3. At a fixed state, both the cut average and the payment
in the middle row of (7.6) have zero first gas coordinate. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ : ℝ} {H₀ : ℝ → ℝ} {L N : ℕ} {κ ν : Type}

theorem slice_cut_field (hg : 1 < γ) (hc : IsCutProfile H₀)
    (φ : ℝ → ℝ) (w : ℝ) (Z : Fin L → ℝ) (Y : ν → ℝ) (P : CutPattern L)
    (t : ℝ) (v : SliceState L κ ν) (A : ℝ → GasMatrix)
    (hA : ∀ x, ∃ h u b : ℝ, h ≠ 0 ∧ b ≠ 0 ∧ A x = triGroup h u b) (l : Fin L) :
    let D := sliceCut γ H₀ φ w Z Y P t v A l
    D = gasGenerator γ 0 (D 2 2) (D 0 1) := by
  let I := {i // P l i}
  let m := fun i => max (v.2.1 (la i)) 0
  let f := fun (i : I) s => blendMass (groupWeight H₀ w Z s) m i.val
  have hf (i : I) : DifferentiableAt ℝ (f i) t := by
    have h (j) := (groupWeight_smooth hc w Z i.val j).differentiable (by simp) t
    exact (HasDerivAt.fun_sum (u := Finset.univ)
      (fun j _ => (h j).hasDerivAt.mul_const (m j))).differentiableAt
  have he := (cut_coordinate_group hg hA (fun i : I => sliceQ φ w Y v (la i.val))
    f t hf (∑ i : I, m i.val) 0 0).1
  simp only [mul_smul_comm,smul_mul_assoc] at he
  exact he

theorem slice_payment_field (hg : 1 < γ) (hc : IsCutProfile H₀) (φ : ℝ → ℝ)
    (Z : Fin L → ℝ) (P : CutPattern L) (t : ℝ) (v : SliceState L κ (Fin (10*N)))
    (U : ℝ → Glass.State) (x : ℝ) (l : Fin L) (d : Fin (10*N)) :
    let B := slicePayment γ H₀ φ Z P t v (fun z => stateMatrix γ (U z)) x l d
    B = gasGenerator γ 0 (B 2 2) (B 0 1) := by
  have he := slice_cut_field hg hc φ (meshWidth 0 N) Z (meshCenter N) P t v
    (fun z => stateMatrix γ (U z)) (fun z => state_tri γ (U z)) l
  by_cases hx : x ∈ meshCell 0 N d.val
  · simp only [slicePayment,indicator_of_mem hx]
    exact cut_coordinate_smul (sliceQ φ (meshWidth 0 N) (meshCenter N) v (la l) x) he
  simpa only [slicePayment,indicator_of_notMem hx,zero_smul] using cut_coordinate_smul 0 he

end Glass.LeafTable
