import Paper.Sections.ColumnControl
import Paper.Sections.AllocatedMass
import Paper.Sections.ProjectionCost

/-! Recover the full matrix equations from the two-coordinate solve. -/
noncomputable section
open Set
open scoped Matrix.Norms.Operator
namespace Glass
variable {γ V h D l u o p i j : ℝ} {Z : ℝ → GasMatrix} {L O I S : GasMatrix}

theorem ColumnControl.equation (hg : 1 < γ) (hc : ColumnControl γ V h Z)
    (hl : MassColumn γ V Z 1 0 (-1) l u L)
    (ho : MassColumn γ V Z (-1) 0 (-1) o p O)
    (hi : MassColumn γ V Z (-1) 0 (-1) i j I)
    (hs : MassColumn γ V Z 0 (-1) 0 (-1) (-1) S) (D z v f y : ℝ) :
    f • rowColumn D L O I + y • S = gasGenerator γ 0 v z ↔
      crossingEq (rowColumn D L O I 0 1) (S 0 1) (rowColumn D L O I 2 2) (S 2 2) z v f y := by
  let M := f • rowColumn D L O I + y • S
  have h₁ : M 0 1 = rowColumn D L O I 0 1 * f + S 0 1*y := by simp [M,mul_comm]
  have h₂ : M 2 2 = rowColumn D L O I 2 2 * f + S 2 2*y := by simp [M,mul_comm]
  constructor
  · intro e
    change M = _ at e
    rw [crossingEq,← h₁,← h₂,e]
    exact ⟨rfl,rfl⟩
  · rw [crossingEq,← h₁,← h₂]
    rintro ⟨rfl,rfl⟩
    have hq : columnQ γ M = 0 := row_cancel D f y
      (hc hl).2.1 (hc ho).2.1 (hc hi).2.1 (hc hs).2.1
    unfold columnQ at hq
    have he := sub_eq_zero.mp ((div_eq_zero_iff.mp hq).resolve_right (alpha_bounds hg).1.ne')
    have hz (r s : Fin 3) (ht : ∀ a b c, triLie a b c r s = 0) : M r s = 0 := by
      have hh {A : GasMatrix} (ha : A = triLie (A 0 0) (A 0 1) (A 2 2)) : A r s = 0 := by
        rw [ha,ht]
      simp [M,rowColumn,hh (hc hl).2.2.2,hh (hc ho).2.2.2,
        hh (hc hi).2.2.2,hh (hc hs).2.2.2]
    change M = _
    ext r s
    fin_cases r <;> fin_cases s <;> simp [gasGenerator,triLie,he]
    all_goals exact hz _ _ (fun _ _ _ => rfl)

theorem ColumnControl.solve (hg : 1 < γ) (hc : ColumnControl γ V h Z)
    (hh : 0 < h) (hD : D = 0 ∨ D = 1)
    (hl : MassColumn γ V Z 1 0 (-1) l u L)
    (ho : MassColumn γ V Z (-1) 0 (-1) o p O)
    (hi : MassColumn γ V Z (-1) 0 (-1) i j I)
    (hs : MassColumn γ V Z 0 (-1) 0 (-1) (-1) S)
    {σ A B q₁ q₂ z r s : ℝ} (hσ : σ = 1 ∨ σ = -1) (hA : 0 < A) (hB : 0 < B)
    (h₁ : 0 ≤ q₁) (h₂ : 0 ≤ q₂) (hz : z ∈ Icc (A*q₁*q₂) (B*q₁*q₂))
    (hr : |r| ≤ z/2) (ht : |s| ≤ z/2) :
    ∃ f y : ℝ, f • rowColumn D L O I + y • S = gasGenerator γ 0 s (-σ*z+r) ∧
      (∀ F Y : ℝ, F • rowColumn D L O I + Y • S = gasGenerator γ 0 s (-σ*z+r) → F = f ∧ Y = y) ∧
      A/(12*h)*(q₁*q₂) ≤ σ*f ∧ σ*f ≤ 2*B/h*(q₁*q₂) ∧ |y| ≤ 18*h*|f| ∧
      ∀ {ι : Type} [Fintype ι] {a b c d : ι → ℝ},
        SplitLaw a → SplitLaw b → SplitLaw c → SplitLaw d →
        AllocatedPair h B q₁ q₂ (rowAllocation a b c d D f y) := by
  rw [mul_assoc,mul_assoc B] at hz
  have hn := hc.near hh hD hl ho hi hs
  obtain ⟨f,y,he,hu,_,_,hf,hf',hy⟩ := hn.solve_signed hσ hA hB h₁ h₂ hz.1 hz.2 hr ht
  have hiff := hc.equation hg hl ho hi hs D (-σ*z+r) s
  refine ⟨f,y,(hiff f y).2 he,fun F Y e => hu F Y ((hiff F Y).1 e),hf,hf',hy,?_⟩
  intro ι inst a b c d ha hb hd hk
  refine ⟨a,b,c,d,D,_,_,_,_,f,y,z,r,s,ha,hb,hd,hk,hD,hn,(le_trans (by positivity) hz.1),
    hz.2,hr,ht,?_,rfl⟩
  rcases hσ with rfl|rfl
  · exact Or.inl (by simpa using he)
  · exact Or.inr (by simpa using he)

end Glass
