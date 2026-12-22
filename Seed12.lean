import Fresh12
import SharpWalk12

open Finset
noncomputable section
namespace Glass.Walk12.Chain.Base
open New12 Initial12 Evolution12 Interaction12
variable {γ δ ε C X : ℝ} {K : Set Point} {B m : ℕ} {x : Chain}
    (h : x.Base γ δ ε C X K B)

theorem initial_key (j : Fin (x.b 0).m) :
    ∃ i : h.book.Key, h.book.time i = 0 ∧ h.book.slot i = j.val := by
  apply h.book.make (Nat.zero_le x.n)
  change 0 < x.bill 0 j.val
  rw [← h.first]
  simpa [atSite] using ((h.rows 0 (Nat.zero_le _)).legal j).2.2.2

def key (j : Fin (x.b 0).m) := Classical.choose (h.initial_key j)
theorem key_data (j : Fin (x.b 0).m) :
    h.labels.birth (h.key j) = 0 ∧ h.labels.start (h.key j) = j.val :=
  Classical.choose_spec (h.initial_key j)

theorem launch (j : Fin (x.b 0).m) :
    h.labels.amount (h.key j) = size ((x.b 0).f j) ∧
    h.labels.dir (h.key j) = orientation ((x.b 0).f j) ∧
    h.path (h.key j) 0 0 = slabPos (x.b 0) 0 j := by
  obtain ⟨ht,hs⟩ := h.key_data j
  refine ⟨?_,?_,?_⟩
  · change x.bill (h.labels.birth _) (h.labels.start _) = _
    rw [ht,hs,← h.first]
    simp [atSite]
  · unfold Transfers.dir Transfers.kind Transfers.sign
    rw [ht,hs]
    simp [labels,Births.track,routing,fam,mark,orientation]
  · simp [path,Transfers.loc,site,hs,FrontHistory.position,G]

theorem from_zero (i : h.book.Key) (hi : h.labels.birth i = 0) :
    ∃ j, h.key j = i := by
  have hp := h.book.pos i
  change 0 < x.bill (h.labels.birth i) (h.labels.start i) at hp
  rw [hi,← h.first] at hp
  have hv : h.labels.start i < (x.b 0).m := by
    by_contra hn
    simp [atSite,hn] at hp
  let j : Fin (x.b 0).m := ⟨_,hv⟩
  exact ⟨j,h.book.unique ((h.key_data j).1.trans hi.symm) (h.key_data j).2⟩

theorem sum_initial (P : h.book.Key → Prop) [DecidablePred P] (w : h.book.Key → ℝ) :
    (∑ i with h.labels.birth i = 0 ∧ P i, w i) =
    ∑ j : Fin (x.b 0).m with P (h.key j), w (h.key j) := by
  symm
  apply sum_bij (fun j _ => h.key j)
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(h.key_data j).1,(mem_filter.mp hj).2⟩
  · intro i _ j _ he
    exact Fin.ext ((h.key_data i).2.symm.trans ((congrArg h.labels.start he).trans (h.key_data j).2))
  · intro i hi
    obtain ⟨j,rfl⟩ := h.from_zero i (mem_filter.mp hi).2.1
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.2⟩,rfl⟩
  · intros; rfl

end Glass.Walk12.Chain.Base
