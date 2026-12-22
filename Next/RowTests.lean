import Next.ChosenRows
import Paper.Sections.BookGeometry

/-! §§7.4, 8.4. Uniform nondegeneracy of the three two-by-two systems in
(7.6) before any allocation coefficients are chosen. -/
noncomputable section
open Set
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]

structure RowTests (h : ℝ) (P : CrossingBook ι κ ν) (M : Labels ι κ ν → GasMatrix) : Prop where
  flag : ∀ l i, P.D l i ∈ Icc (0:ℝ) 1
  ad : ∀ l i, NearCrossing h
    (rowColumn (P.D l i) (M (la l)) (sumColumn M P.send) (M (ld i)) 0 1) (M (lk P.dest) 0 1)
    (rowColumn (P.D l i) (M (la l)) (sumColumn M P.send) (M (ld i)) 2 2) (M (lk P.dest) 2 2)
  ak : ∀ l r, NearCrossing h
    (rowColumn 0 (M (la l)) (sumColumn M P.send) (sumColumn M P.send) 0 1) (M (lk r) 0 1)
    (rowColumn 0 (M (la l)) (sumColumn M P.send) (sumColumn M P.send) 2 2) (M (lk r) 2 2)
  kd : ∀ r i, NearCrossing h
    (rowColumn 0 (M (la (P.payer r))) (M (ld i)) (M (ld i)) 0 1) (M (lk r) 0 1)
    (rowColumn 0 (M (la (P.payer r))) (M (ld i)) (M (ld i)) 2 2) (M (lk r) 2 2)

theorem RowTests.of_columns {γ V h : ℝ} {Z : ℝ → GasMatrix}
    {P : CrossingBook ι κ ν} {M : Labels ι κ ν → GasMatrix}
    (hg : 1 < γ) (hh : 0 < h) (hc : P.Columns γ V Z M) (hz : ColumnControl γ V h Z) :
    RowTests h P M := by
  refine ⟨?_,?_,?_,?_⟩
  · intro l i
    rcases hc.flag l i with he|he <;> rw [he] <;> simp
  · intro l i
    obtain ⟨_,hl⟩ := hc.left l
    obtain ⟨_,hi⟩ := hc.input hg i
    exact ColumnControl.near hz hh (hc.flag l i) hl hc.out hi (hc.stationary P.dest)
  · intro l r
    obtain ⟨_,hl⟩ := hc.left l
    exact ColumnControl.near hz hh (Or.inl rfl) hl hc.out hc.out (hc.stationary r)
  · intro r i
    obtain ⟨_,hl⟩ := hc.left (P.payer r)
    obtain ⟨_,hi⟩ := hc.input hg i
    exact ColumnControl.near hz hh (Or.inl rfl) hl hi hi (hc.stationary r)

end Glass
