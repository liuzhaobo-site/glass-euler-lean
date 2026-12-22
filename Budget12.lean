import Walk12

/-! At time zero the birth book counts exactly the physical row. The
moving budget omits the contact family without changing the mesh. -/
noncomputable section
namespace Glass.Walk12.Chain.Base
open New12 Initial12 Interaction12 Evolution12 Finset
variable {γ δ ε C X : ℝ} {K : Set Point} {B : ℕ} {x : Chain}
    (h : x.Base γ δ ε C X K B)

theorem initial : (h.book.track h.routing).cohort.initial = mass (x.b 0) := by
  unfold Cohort.initial
  simp only [Nat.le_zero]
  rw [mass_range]
  change (∑ i : h.book.Key with h.book.time i = 0, h.book.value i) = _
  have cover (j : ℕ) (hj : 0 < h.book.fund 0 j) : j ∈ range (x.b 0).m := by
    change 0 < x.bill 0 j at hj
    rw [← h.first] at hj
    apply mem_range.mpr
    by_contra hn
    simp [atSite,hn] at hj
  rw [h.book.row (Nat.zero_le _) _ cover]
  exact sum_congr rfl fun j _ => (h.first j).symm

theorem mobile : (h.book.track h.routing).mobile =
    ∑ j, if family ((x.b 0).f j) = 1 then 0 else size ((x.b 0).f j) := by
  let D := (range (x.b 0).m).filter fun j => fam (x.b 0) j ≠ 1
  have sites : (∑ j ∈ D, h.book.fund 0 j) =
      ∑ j, if family ((x.b 0).f j) = 1 then 0 else size ((x.b 0).f j) := by
    unfold D
    rw [sum_filter,← Fin.sum_univ_eq_sum_range
      (fun j => if fam (x.b 0) j ≠ 1 then h.book.fund 0 j else 0)]
    apply sum_congr rfl
    intro j _
    have he : h.book.fund 0 j.val = size ((x.b 0).f j) :=
      (h.first j.val).symm.trans (by simp [atSite])
    simp [he,fam]
  rw [← sites]
  unfold Transfers.mobile
  change (∑ i : h.book.Key with h.book.time i ≤ 0 ∧
    fam (x.b (h.book.time i)) (h.book.slot i) ≠ 1, h.book.value i) = _
  simp_rw [← h.book.read (Nat.zero_le x.n),sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases hi : h.book.time i = 0
  · have hp := h.book.pos i
    unfold Births.value at hp
    rw [hi] at hp
    change 0 < x.bill 0 (h.book.slot i) at hp
    rw [← h.first] at hp
    have hj : h.book.slot i < (x.b 0).m := by
      by_contra hn
      simp [atSite,hn] at hp
    simp [hi,D,hj]
  simp [hi]
end Glass.Walk12.Chain.Base

