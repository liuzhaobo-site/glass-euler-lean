import Paper.Sections.Allocation
import Paper.Sections.ConjugateColumn
import Paper.Sections.Inverse

/-! §7.4. Assemble the two columns for each allocation equation. At a
designated crossing the first column contains two ordinary d columns
and one subtraction, all before the 3,2 component solve. -/
noncomputable section
open Set
open scoped Matrix.Norms.Operator
namespace Glass

def rowColumn (D : ℝ) (L O I : GasMatrix) : GasMatrix :=
  L + (1+D) • O - D • I

def columnQ (γ : ℝ) (M : GasMatrix) := (M 0 0 - beta γ * M 2 2)/alpha γ

theorem columnQ_eq {γ r : ℝ} (hg : 1 < γ) {M : GasMatrix}
    (he : M 0 0 = alpha γ*r + beta γ*M 2 2) : columnQ γ M = r := by
  rw [columnQ,he,add_sub_cancel_right,mul_div_cancel_left₀ _ (alpha_bounds hg).1.ne']

theorem row_cancel {γ : ℝ} {L O I S : GasMatrix} (D f y : ℝ)
    (hl : columnQ γ L = 1) (ho : columnQ γ O = -1)
    (hi : columnQ γ I = -1) (hs : columnQ γ S = 0) :
    columnQ γ (f • rowColumn D L O I + y • S) = 0 := by
  have h : columnQ γ (f • rowColumn D L O I + y • S) =
      f*(columnQ γ L+(1+D)*columnQ γ O-D*columnQ γ I)+y*columnQ γ S := by
    simp only [columnQ,rowColumn,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      smul_eq_mul,div_eq_mul_inv]
    ring
  rw [h,hl,ho,hi,hs]
  ring

theorem row_near {h δ γ D : ℝ} {L O I S : GasMatrix} (hh : 0 < h)
    (hδ : δ ≤ min (h/16) (1/4)) (hD : D = 0 ∨ D = 1)
    (hl : ‖L - gasGenerator γ 1 0 (-h)‖ ≤ δ)
    (ho : ‖O - gasGenerator γ (-1) 0 (-h)‖ ≤ δ)
    (hi : ‖I - gasGenerator γ (-1) 0 (-h)‖ ≤ δ)
    (hs : ‖S - gasGenerator γ 0 (-1) 0‖ ≤ δ) :
    NearCrossing h (rowColumn D L O I 0 1) (S 0 1) (rowColumn D L O I 2 2) (S 2 2) := by
  have he {M N : GasMatrix} (h : ‖M-N‖ ≤ δ) (i j : Fin 3) :
      |M i j - N i j| ≤ δ := (gasMatrix_entry_le (M-N) i j).trans h
  have h₁ := he hl 0 1
  have h₂ := he ho 0 1
  have h₃ := he hi 0 1
  have h₄ := he hs 0 1
  have h₅ := he hl 2 2
  have h₆ := he ho 2 2
  have h₇ := he hi 2 2
  have h₈ := he hs 2 2
  obtain ⟨ha,hb⟩ := le_min_iff.mp hδ
  simp [gasGenerator,triLie,abs_le] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  refine ⟨hh,?_,?_,?_,?_⟩
  · rcases hD with rfl|rfl <;> simp [rowColumn,abs_le] <;>
      constructor <;> linarith only [ha,h₁,h₂,h₃]
  · rw [abs_le]
    constructor <;> linarith only [hb,h₄]
  · rcases hD with rfl|rfl <;> simp [rowColumn,abs_le] <;>
      constructor <;> linarith only [ha,h₅,h₆,h₇]
  · rw [abs_le]
    constructor <;> linarith only [hb,h₈]

end Glass

