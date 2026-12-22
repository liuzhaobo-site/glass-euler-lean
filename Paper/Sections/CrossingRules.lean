import Paper.Sections.ProjectedRow

/-! The three rows of (7.6), using the actual Lie brackets. In the last
row O is replaced by the input column I. In the middle row U is the
unprojected correction (including its indicator). -/
noncomputable section
open Set
open scoped Matrix.Norms.Operator
namespace Glass

theorem crossing_rules {γ h₀ : ℝ} (hg : 1 < γ) (hh₀ : 0 < h₀) :
    ∃ δ A B : ℝ, 0 < δ ∧ 0 < A ∧ 0 < B ∧
    ∀ x y h : ℝ, |x| ≤ δ → |y| ≤ δ → h ∈ Icc (h₀/2) (2*h₀) →
    ∀ {ι : Type*} (q v : ι → ℝ) (R : ι → GasMatrix) (m n : ι),
      v m - v n ∈ Icc (1/2:ℝ) 3 → 0 ≤ q m → 0 ≤ q n →
    ∀ {Z : ℝ → GasMatrix} {V : ℝ}, ColumnControl γ V h₀ Z →
    ∀ {L O I S : GasMatrix} {l u o p i j : ℝ},
      MassColumn γ V Z 1 0 (-1) l u L →
      MassColumn γ V Z (-1) 0 (-1) o p O →
      MassColumn γ V Z (-1) 0 (-1) i j I →
      MassColumn γ V Z 0 (-1) 0 (-1) (-1) S →
    let T := mixB h q v R m n
    let a := shockField γ (-1) x
    let d := shockField γ 1 y
    let k := gasGenerator γ 0 (-1) 0
    (R m = a → R n = d → ∀ D : ℝ, (D = 0 ∨ D = 1) →
      RowSolved h₀ A B 1 (q m) (q n) D L O I S T) ∧
    (R m = a → R n = k → ∀ U : GasMatrix, U = gasGenerator γ 0 (U 2 2) (U 0 1) →
      RowSolved h₀ A B 1 (q m) (q n) 0 L O I S (T - clipBall (‖T‖/2) U)) ∧
    (R m = k → R n = d → RowSolved h₀ A B (-1) (q m) (q n) 0 L I I S T) := by
  obtain ⟨δ,A,B,hδ,hA,hB,h⟩ := bracket_cost hg hh₀
  refine ⟨δ,A,B,hδ,hA,hB,?_⟩
  intro x y w hx hy hw ι q v R m n hv hm hn Z V hc L O I S l u o p i j hl ho hi hs T a d k
  obtain ⟨had,hak,hkd⟩ := h x y w hx hy hw q v R m n hv hm hn
  have hzero : (0 : GasMatrix) = gasGenerator γ 0 ((0 : GasMatrix) 2 2)
      ((0 : GasMatrix) 0 1) := by
    ext r s
    fin_cases r <;> fin_cases s <;> simp [gasGenerator,triLie]
  refine ⟨?_,?_,?_⟩
  · intro ha hd D hD
    obtain ⟨h₁,h₂⟩ := had ha hd
    have he : T = triLie 0 (-(1:ℝ)*(-T 0 1)) 0 := by simpa only [neg_one_mul,neg_neg] using h₂
    have sol := hc.projected hg hh₀ hD hl ho hi hs (Or.inl rfl) hA hB hm hn h₁ he hzero
    simpa only [clipBall,smul_zero,sub_zero] using sol
  · intro ha hk U hu
    obtain ⟨h₁,h₂⟩ := hak ha hk
    exact hc.projected hg hh₀ (Or.inl rfl) hl ho hi hs (Or.inl rfl) hA hB hm hn h₁
      (by simpa only [neg_one_mul,neg_neg] using h₂) hu
  · intro hk hd
    obtain ⟨h₁,h₂⟩ := hkd hk hd
    have he : T = triLie 0 (-(-1:ℝ)*(T 0 1)) 0 := by simpa only [neg_neg,one_mul] using h₂
    have sol := hc.projected hg hh₀ (Or.inl rfl) hl hi hi hs (Or.inr rfl) hA hB hm hn h₁ he hzero
    simpa only [clipBall,smul_zero,sub_zero] using sol

end Glass
