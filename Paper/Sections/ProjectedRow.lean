import Paper.Sections.MatrixSolve
import Paper.Sections.CutCoordinate
import Paper.Sections.BracketCost

/-! Solve (7.6) with a projected correction using the induced infinity norm. -/
noncomputable section
open Set NNReal
open scoped Matrix.Norms.Operator
namespace Glass
variable {γ V h D l u o p i j : ℝ} {Z : ℝ → GasMatrix} {L O I S : GasMatrix}

theorem third_norm (z : ℝ) : ‖triLie 0 z 0‖ = |z| := by
  refine le_antisymm ?_ (gasMatrix_entry_le (triLie 0 z 0) 0 1)
  rw [← Real.norm_eq_abs, ← coe_nnnorm, ← coe_nnnorm z, NNReal.coe_le_coe,
    Matrix.linfty_opNNNorm_def]
  apply Finset.sup_le
  intro i _
  fin_cases i <;> simp [triLie,Fin.sum_univ_succ]

def RowSolved (h A B σ q₁ q₂ D : ℝ) (L O I S T : GasMatrix) : Prop :=
    ∃ f y : ℝ, f • rowColumn D L O I + y • S = T ∧
      (∀ F Y : ℝ, F • rowColumn D L O I + Y • S = T → F = f ∧ Y = y) ∧
      A/(12*h)*(q₁*q₂) ≤ σ*f ∧ σ*f ≤ 2*B/h*(q₁*q₂) ∧ |y| ≤ 18*h*|f| ∧
      ∀ {ι : Type} [Fintype ι] {a b c d : ι → ℝ},
        SplitLaw a → SplitLaw b → SplitLaw c → SplitLaw d →
        AllocatedPair h B q₁ q₂ (rowAllocation a b c d D f y)

theorem ColumnControl.projected (hg : 1 < γ) (hc : ColumnControl γ V h Z)
    (hh : 0 < h) (hD : D = 0 ∨ D = 1)
    (hl : MassColumn γ V Z 1 0 (-1) l u L)
    (ho : MassColumn γ V Z (-1) 0 (-1) o p O)
    (hi : MassColumn γ V Z (-1) 0 (-1) i j I)
    (hs : MassColumn γ V Z 0 (-1) 0 (-1) (-1) S)
    {σ A B q₁ q₂ z : ℝ} (hσ : σ = 1 ∨ σ = -1) (hA : 0 < A) (hB : 0 < B)
    (h₁ : 0 ≤ q₁) (h₂ : 0 ≤ q₂) (hz : z ∈ Icc (A*q₁*q₂) (B*q₁*q₂))
    {T U : GasMatrix} (he : T = triLie 0 (-σ*z) 0)
    (hu : U = gasGenerator γ 0 (U 2 2) (U 0 1)) :
    RowSolved h A B σ q₁ q₂ D L O I S (T - clipBall (‖T‖/2) U) := by
  have hz₀ : 0 ≤ z := le_trans (by positivity) hz.1
  let P := clipBall (‖T‖/2) U
  have hnorm : ‖T‖ = z := by
    rw [he,third_norm,abs_mul,abs_neg,abs_of_nonneg hz₀]
    rcases hσ with rfl|rfl <;> simp
  have hp : ‖P‖ ≤ z/2 := by
    unfold P
    rw [clipBall_norm,hnorm,max_eq_left (by positivity : 0 ≤ z/2)]
    exact min_le_left _ _
  have eq : T - P = gasGenerator γ 0 (-(P 2 2)) (-σ*z + -(P 0 1)) := by
    have hP : P = gasGenerator γ 0 (P 2 2) (P 0 1) := cut_coordinate_clip _ hu
    conv => lhs; rw [he,hP]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [gasGenerator,triLie,sub_eq_add_neg]
  change RowSolved _ _ _ _ _ _ _ _ _ _ _ (T - P)
  rw [eq]
  exact hc.solve hg hh hD hl ho hi hs hσ hA hB h₁ h₂ hz
    (by rw [abs_neg]; exact (gasMatrix_entry_le P 0 1).trans hp)
    (by rw [abs_neg]; exact (gasMatrix_entry_le P 2 2).trans hp)

end Glass
