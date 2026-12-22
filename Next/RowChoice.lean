import Paper.Sections.BookRealize
import Paper.Sections.RowLipschitz

/-! §7.4. The coefficients in (7.6) as explicit functions of the columns
and the load. No witness of solvability enters the definition. -/
noncomputable section
open Set
namespace Glass

/-- Cramer's rule in components (3,2), read from entries (0,1) and (2,2). -/
def rowChoice (D : ℝ) (L O I S T : GasMatrix) : ℝ × ℝ :=
  let R := rowColumn D L O I
  let det := R 0 1 * S 2 2 - S 0 1 * R 2 2
  ((S 2 2 * T 0 1 - S 0 1 * T 2 2) / det,
   (R 0 1 * T 2 2 - R 2 2 * T 0 1) / det)

@[simp] theorem rowChoice_zero (D : ℝ) (L O I S : GasMatrix) :
    rowChoice D L O I S 0 = 0 := by
  simp [rowChoice]

variable {t D : ℝ} {L O I S T : GasMatrix}
    (hn : NearCrossing t (rowColumn D L O I 0 1) (S 0 1) (rowColumn D L O I 2 2) (S 2 2))

include hn

/-- This two-coordinate equation holds for arbitrary loads, even before
checking the cancellation of the remaining coordinates. -/
theorem rowChoice_crossing (T : GasMatrix) :
    crossingEq (rowColumn D L O I 0 1) (S 0 1) (rowColumn D L O I 2 2) (S 2 2)
      (T 0 1) (T 2 2) (rowChoice D L O I S T).1 (rowChoice D L O I S T).2 := by
  obtain ⟨f,y,he,_⟩ := hn.solve (T 0 1) (T 2 2)
  obtain ⟨hf,hy⟩ := hn.formula he
  rw [hf,hy] at he
  exact he

theorem rowChoice_of_eq {f y : ℝ} (he : f • rowColumn D L O I + y • S = T) :
    rowChoice D L O I S T = (f,y) := by
  have hx : crossingEq (rowColumn D L O I 0 1) (S 0 1)
      (rowColumn D L O I 2 2) (S 2 2) (T 0 1) (T 2 2) f y := by
    constructor
    · simpa [mul_comm] using congrArg (fun M : GasMatrix => M 0 1) he
    · simpa [mul_comm] using congrArg (fun M : GasMatrix => M 2 2) he
  obtain ⟨hf,hy⟩ := hn.formula hx
  exact Prod.ext hf.symm hy.symm

omit hn in
theorem RowSolved.rowChoice_eq {h A B σ q p : ℝ} (hs : RowSolved h A B σ q p D L O I S T)
    (hnear : NearCrossing t (rowColumn D L O I 0 1) (S 0 1) (rowColumn D L O I 2 2) (S 2 2)) :
    (rowChoice D L O I S T).1 • rowColumn D L O I + (rowChoice D L O I S T).2 • S = T := by
  obtain ⟨f,y,he,_⟩ := hs
  rw [rowChoice_of_eq hnear he]
  exact he

omit hn in
theorem RowSolved.rowChoice_book {h A B σ q p speed : ℝ}
    (hs : RowSolved h A B σ q p D L O I S T)
    (hnear : NearCrossing t (rowColumn D L O I 0 1) (S 0 1) (rowColumn D L O I 2 2) (S 2 2))
    (hv : speed ∈ Icc (1/2:ℝ) 3) :
    BookEquation True speed D (rowChoice D L O I S T).1 (rowChoice D L O I S T).2
      L O I S T T :=
  ⟨fun _ => ⟨hv,rfl,hs.rowChoice_eq hnear⟩,fun h => (h trivial).elim⟩

end Glass
