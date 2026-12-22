import Paper.Sections.MassColumns
import Paper.Sections.BaseColumn
import Paper.Sections.TriColumn

/-! The perturbation test for (7.6) from integrated mass derivatives. -/
noncomputable section
open Set
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ V C : ℝ} {Z : ℝ → GasMatrix} {a b t lo hi : ℝ} {M : GasMatrix}

theorem MassColumn.triangular (hg : 1 < γ)
    (hz : ∀ x, ∃ h t s : ℝ, h ≠ 0 ∧ s ≠ 0 ∧ Z x = triGroup h t s)
    (hm : MassColumn γ V Z a b t lo hi M) : M = triLie (M 0 0) (M 0 1) (M 2 2) := by
  cases hm with
  | a p m φ l _ _ _ _ _ _ => exact principal_tri hg hz (-1) p m φ l
  | d m φ l _ _ _ _ _ => exact principal_tri hg hz 1 _ m φ l
  | simple a b t φ _ _ _ _ => exact ordinary_tri hz φ γ a b t
  | avg w φ _ _ _ _ _ => exact weighted_ordinary_tri hz w φ γ (-1) 0 (-1)

theorem MassColumn.kind (hm : MassColumn γ V Z a b t lo hi M) :
    (a = 1 ∧ b = 0 ∧ t = -1) ∨ (a = -1 ∧ b = 0 ∧ t = -1) ∨
    (a = 0 ∧ b = -1 ∧ t = 0) := by
  cases hm with
  | simple a b t φ h _ _ _ => exact Or.inr h
  | _ => simp

def ColumnControl (γ V h : ℝ) (Z : ℝ → GasMatrix) : Prop :=
  ∀ {r s u lo hi : ℝ} {M : GasMatrix}, MassColumn γ V Z r s u lo hi M →
    ‖M - gasGenerator γ r s (h*u)‖ ≤ min (h/16) (1/4) ∧
    columnQ γ M = r ∧ M 2 2 ∈ Icc lo hi ∧ M = triLie (M 0 0) (M 0 1) (M 2 2)

theorem column_control (hg : 1 < γ) (q S : ℝ) (hC : 0 < C) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
    ∀ A : GasMatrix, ‖A-gasMatrix γ q 0 S‖ ≤ r → ∀ V : ℝ, 0 ≤ V → V ≤ c →
    ∀ Z : ℝ → GasMatrix, Continuous Z → (∀ x, ‖Z x-A‖ ≤ C*V) →
    (∀ x, ∃ h t s : ℝ, h ≠ 0 ∧ s ≠ 0 ∧ Z x = triGroup h t s) →
    ColumnControl γ V (gasH γ q S) Z := by
  have hh : 0 < gasH γ q S := Real.exp_pos _
  let η := min (gasH γ q S/16) (1/4)
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨r,c,L,hr,hc,hL,h⟩ := massColumns hg (gasMatrix_isUnit γ q 0 S) hC
  obtain ⟨r',hr',hb⟩ := base_columns γ q S η hp
  refine ⟨min r r', min c (η/2/L),by positivity,by positivity,?_⟩
  intro A hA V hv ht Z hcZ hz htri a b t lo hi M hm
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hA
  obtain ⟨hc₁,hc₂⟩ := le_min_iff.mp ht
  obtain ⟨he,hq,hs⟩ := h A hr₁ V hv hc₁ Z hcZ hz htri hm
  refine ⟨hb A M hr₂ a b t hm.kind (he.trans ?_), hq,hs,hm.triangular hg htri⟩
  rw [mul_comm]
  exact (le_div_iff₀ hL).mp hc₂

variable {h D l u o p i j : ℝ} {L O I S : GasMatrix}

theorem ColumnControl.near (hc : ColumnControl γ V h Z) (hh : 0 < h)
    (hD : D = 0 ∨ D = 1)
    (hl : MassColumn γ V Z 1 0 (-1) l u L)
    (ho : MassColumn γ V Z (-1) 0 (-1) o p O)
    (hi : MassColumn γ V Z (-1) 0 (-1) i j I)
    (hs : MassColumn γ V Z 0 (-1) 0 (-1) (-1) S) :
    NearCrossing h (rowColumn D L O I 0 1) (S 0 1) (rowColumn D L O I 2 2) (S 2 2) := by
  refine row_near (γ := γ) hh le_rfl hD ?_ ?_ ?_ ?_
  · simpa only [mul_neg_one] using (hc hl).1
  · simpa only [mul_neg_one] using (hc ho).1
  · simpa only [mul_neg_one] using (hc hi).1
  · simpa only [mul_zero] using (hc hs).1

theorem ColumnControl.designated (hc : ColumnControl γ V h Z)
    {m n f y z : ℝ}
    (hl : MassColumn γ V Z 1 0 (-1) 0 (4*shockCoeff γ*m^2) L)
    (ho : MassColumn γ V Z (-1) 0 (-1) 0 0 O)
    (hi : MassColumn γ V Z (-1) 0 (-1) (-deriv (jump γ) n) (-deriv (jump γ) n) I)
    (hs : MassColumn γ V Z 0 (-1) 0 (-1) (-1) S) (hf : 0 ≤ f)
    (he : crossingEq (rowColumn D L O I 0 1) (S 0 1) (rowColumn D L O I 2 2) (S 2 2) z 0 f y) :
    y = L 2 2*f+D*deriv (jump γ) n*f ∧ 0 ≤ L 2 2*f ∧
      L 2 2*f ≤ 4*shockCoeff γ*m^2*f := by
  have hd {x b : ℝ} (h : x ∈ Icc b b) : x = b := le_antisymm h.2 h.1
  have eq : rowColumn D L O I 2 2 = L 2 2 + D*deriv (jump γ) n := by
    simp [rowColumn,hd (hc ho).2.2.1,hd (hc hi).2.2.1]
  rw [eq,hd (hc hs).2.2.1] at he
  exact he.designated (hc hl).2.2.1.1 (hc hl).2.2.1.2 hf

end Glass
