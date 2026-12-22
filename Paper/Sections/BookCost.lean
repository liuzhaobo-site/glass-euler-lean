import Paper.Sections.CrossingBook

/-! §7.4 and §8.2. The same book gives both the absolute spending
estimate and the signed column equation, including omitted entries. -/
open Finset
open scoped Classical
namespace Glass

variable {ι κ ν Λ : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype Λ]
  {h B σ q p D f y : ℝ} {L O I S T : GasMatrix}

theorem SolvedEntry.solvedPair (he : SolvedEntry h B σ q p D f y L O I S T)
    {u v b k : Λ → ℝ} (hu : SplitLaw u) (hv : SplitLaw v)
    (hb : SplitLaw b) (hk : SplitLaw k) (hd : D = 0 ∨ D = 1) :
    SolvedPair h B σ q p (rowAllocation u v b k D f y) := by
  rcases he with ⟨rfl,rfl,_⟩|⟨_,_,hr,heq⟩
  · exact Or.inl (by funext i; simp [rowAllocation])
  exact hr.solvedPair heq hu hv hb hk hd

theorem SolvedEntry.row_eq (he : SolvedEntry h B σ q p D f y L O I S T) :
    f • rowColumn D L O I + y • S = T := by
  rcases he with ⟨rfl,rfl,rfl⟩|⟨_,_,_,heq⟩
  · simp
  exact heq

theorem sumColumn_pair (M : Λ → GasMatrix) (r : ι → κ → Λ → ℝ) :
    sumColumn M (fun n => ∑ i, ∑ j, r i j n) = ∑ i, ∑ j, sumColumn M (r i j) := by
  unfold sumColumn
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

namespace CrossingBook
variable {P : CrossingBook ι κ ν} {a : ι → ℝ} {d : κ → ℝ} {k : ν → ℝ}
    {M : Labels ι κ ν → GasMatrix} {Tad : ι → κ → GasMatrix}
    {Tak : ι → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}

theorem Rules.costCell (hr : P.Rules h B a d k M Tad Tak Tkd) :
    SolvedCell h B a d k P.rate := by
  have hs : SplitLaw P.send := (send_full ld hr.weight).law
  refine ⟨P.rowAD,P.rowAK,P.rowKD,?_,?_,?_,fun _ => rfl⟩
  · exact fun l i => (hr.ad l i).solvedPair (atom_full _).law hs (atom_full _).law
      (atom_full _).law (hr.flag l i)
  · exact fun l r => (hr.ak l r).solvedPair (atom_full _).law hs (atom_full _).law
      (atom_full _).law (Or.inl rfl)
  · exact fun r i => (hr.kd r i).solvedPair (atom_full _).law (atom_full _).law
      (atom_full _).law (atom_full _).law (Or.inl rfl)

theorem Rules.columnAD (hr : P.Rules h B a d k M Tad Tak Tkd) (l : ι) (i : κ) :
    sumColumn M (P.rowAD l i) = Tad l i := by
  rw [rowAD,alloc_column,atom_column,atom_column,atom_column]
  exact (hr.ad l i).row_eq

theorem Rules.columnAK (hr : P.Rules h B a d k M Tad Tak Tkd) (l : ι) (r : ν) :
    sumColumn M (P.rowAK l r) = Tak l r := by
  rw [rowAK,alloc_column,atom_column,atom_column]
  -- The subtracted input column has coefficient D = 0 here.
  simpa only [rowColumn,zero_smul] using (hr.ak l r).row_eq

theorem Rules.columnKD (hr : P.Rules h B a d k M Tad Tak Tkd) (r : ν) (i : κ) :
    sumColumn M (P.rowKD r i) = Tkd r i := by
  rw [rowKD,alloc_column,atom_column,atom_column,atom_column]
  exact (hr.kd r i).row_eq

theorem Rules.column (hr : P.Rules h B a d k M Tad Tak Tkd) :
    sumColumn M P.rate =
      (∑ l, ∑ i, Tad l i) + (∑ l, ∑ r, Tak l r) + (∑ r, ∑ i, Tkd r i) := by
  calc
    _ = sumColumn M (fun n => ∑ l, ∑ i, P.rowAD l i n) +
        sumColumn M (fun n => ∑ l, ∑ r, P.rowAK l r n) +
        sumColumn M (fun n => ∑ r, ∑ i, P.rowKD r i n) := by
      simp only [sumColumn,rate,add_smul,Finset.sum_add_distrib]
    _ = _ := by
      rw [sumColumn_pair M P.rowAD,sumColumn_pair M P.rowAK,sumColumn_pair M P.rowKD]
      simp only [hr.columnAD,hr.columnAK,hr.columnKD]

end CrossingBook
end Glass
