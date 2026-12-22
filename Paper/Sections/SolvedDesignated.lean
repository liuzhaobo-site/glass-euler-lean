import Paper.Sections.AllocationTrial
import Paper.Sections.DesignatedRow

/-! §9.2. In a designated active AD row the right side is the uncorrected
bracket. The reference h controls the coefficient matrix, while the local
reconstruction scale multiplies the bracket. -/
noncomputable section
open Set
namespace Glass
variable {γ h A B ma md p q f y : ℝ} {L O I S T : GasMatrix}

theorem matrix_designated
    (he : f • rowColumn 1 L O I + y • S = T)
    (hn : NearCrossing h (rowColumn 1 L O I 0 1) (S 0 1) (rowColumn 1 L O I 2 2) (S 2 2))
    (hl : 0 ≤ L 2 2) (ho : O 2 2 = 0) (hi : I 2 2 = -deriv (jump γ) md)
    (hs : S 2 2 = -1) (hz : A*(ma*p)*(md*q) ≤ -T 0 1) (ht : T 2 2 = 0) :
    DesignatedRow γ h A ma md p q y := by
  have hr : rowColumn 1 L O I 2 2 = L 2 2 + deriv (jump γ) md := by
    simp [rowColumn,ho,hi]
  have heq : crossingEq (rowColumn 1 L O I 0 1) (S 0 1) (rowColumn 1 L O I 2 2)
      (S 2 2) (T 0 1) 0 f y := by
    rw [← ht,← he]
    simp [crossingEq,mul_comm]
  rw [hr,hs] at hn heq
  exact ⟨_,_,_, -T 0 1,f,hn,hl,by rwa [← mul_assoc],by rwa [neg_neg]⟩

/-- RowSolved certifies the reference scale is positive. The AD columns
supply the actual near matrix. Their existential mass need not be the
principal mass, so the input entropy coordinate is identified explicitly. -/
theorem RowSolved.designated (hr : RowSolved h A B 1 (ma*p) (md*q) 1 L O I S T)
    (he : f • rowColumn 1 L O I + y • S = T) (hc : AdColumns h L O I S T)
    (hi : I 2 2 = -deriv (jump γ) md) (hz : A*(ma*p)*(md*q) ≤ -T 0 1) :
    DesignatedRow γ h A ma md p q y := by
  obtain ⟨ht,_,_,_,_,_,_,ctrl,hl,ho,hI,hs⟩ := hc
  exact matrix_designated he (ctrl.near hr.h_pos (Or.inr rfl) hl ho hI hs)
    (ctrl hl).2.2.1.1 (le_antisymm (ctrl ho).2.2.1.2 (ctrl ho).2.2.1.1)
    hi (le_antisymm (ctrl hs).2.2.1.2 (ctrl hs).2.2.1.1) hz ht

/-- Uniform over all label sets and all active designated rows. -/
def DesignatedMix (γ h δ A : ℝ) : Prop :=
  ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {P : CrossingBook ι κ ν}
    {w V : ℝ} {Z : ℝ → GasMatrix} {Q v Rv : Labels ι κ ν → ℝ}
    {R M : Labels ι κ ν → GasMatrix} {U : ι → ν → GasMatrix}
    {Tad : ι → κ → GasMatrix} {Tak : ι → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}
    {adOn : ι → κ → Prop} {akOn : ι → ν → Prop} {kdOn : ν → κ → Prop},
    P.Geometry γ h δ w V Z Q Rv R M →
    P.Equations γ w Q v R M U Tad Tak Tkd adOn akOn kdOn →
    P.Columns γ V Z M →
    ∀ (l : ι) (i : κ), adOn l i → P.D l i = 1 →
    ∀ {ma md p q : ℝ}, Q (la l) = ma*p → Q (ld i) = md*q →
    M (ld i) 2 2 = -deriv (jump γ) md → DesignatedRow γ h A ma md p q (P.yad l i)

theorem designated_mix (hg : 1 < γ) (hh : 0 < h) :
    ∃ δ A : ℝ, 0 < δ ∧ 0 < A ∧ DesignatedMix γ h δ A := by
  obtain ⟨δ,A,B,hδ,hA,_,cost⟩ := bracket_cost hg hh
  refine ⟨δ,A,hδ,hA,?_⟩
  intro ι κ ν _ _ _ P w V Z Q v Rv R M U Tad Tak Tkd adOn akOn kdOn G E C l i hon hD
    ma md p q hq₁ hq₂ hi
  obtain ⟨hv,ht,he⟩ := (E.ad l i).1 hon
  rw [hD] at he
  have hz := ((cost _ _ _ (G.a l).1 (G.d i).1 G.scale Q v R (la l) (ld i)
    hv (G.density _) (G.density _)).1 (G.a l).2 (G.d i).2).1.1
  obtain ⟨_,hl⟩ := C.left l
  obtain ⟨_,hI⟩ := C.input hg i
  have hs := C.stationary P.dest
  refine matrix_designated he (ColumnControl.near G.control hh (Or.inr rfl) hl C.out hI hs)
    (G.control hl).2.2.1.1 (C.out_entropy G.control) hi
    (le_antisymm (G.control hs).2.2.1.2 (G.control hs).2.2.1.1)
    ?_ (C.ad_columns hg G E l i).1
  rwa [ht,← hq₁,← hq₂]

end Glass
