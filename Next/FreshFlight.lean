import Next.LocationMass
import Next.PassiveSlice

open Finset Set
namespace Glass.MeetingOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} {L R : ℕ → Finset ι}

def activeAt (H : MeetingOrder ι N L R) (n j : ℕ) (k : Fin 4) :=
  univ.filter (fun i => H.pos n i = j ∧ H.born i ≤ n ∧ n < H.died i ∧ H.family i = k)

/-- An excess above the newly born mass witnesses a surviving initial label. -/
theorem fresh_flight (H : MeetingOrder ι N L R) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {C : ℝ} (hc : 0 ≤ C) (hs : 8*C*H.stock w 0 ≤ 1)
    (hcost : ∀ k < N, (∑ i ∈ univ.filter (fun i => H.born i = k+1), w i) ≤
      C * (∑ i ∈ L k, w i) * (∑ j ∈ R k, w j))
    {n m : ℕ} (hn : n ≤ N) (x : Fin m → ℝ) (f : Fin m → SliceFront)
    (hc₀ : ∀ j, |(f j).left| ≤ ∑ i ∈ H.activeAt n j.val 0, w i)
    (hc₂ : ∀ j, |(f j).right| ≤ ∑ i ∈ H.activeAt n j.val 2, w i)
    {a b : ℝ}
    (hl : ∀ (j : Fin m) i, i ∈ H.activeAt n j.val 0 → H.born i = 0 → DirectFlight a b (x j) false)
    (hr : ∀ (j : Fin m) i, i ∈ H.activeAt n j.val 2 → H.born i = 0 → DirectFlight a b (x j) true) :
    ∃ fresh : Fin m → ℝ, (∀ j, 0 ≤ fresh j) ∧
      (∑ j, fresh j) ≤ 8*C*H.moving w 0*H.stock w 0 ∧
      (∀ j, fresh j < |(f j).left| → DirectFlight a b (x j) false) ∧
      (∀ j, fresh j < |(f j).right| → DirectFlight a b (x j) true) := by
  let S := univ.filter (fun i => 0 < H.born i ∧ H.born i ≤ n)
  let fresh := fun j : Fin m => ∑ i ∈ S.filter (fun i => H.pos n i = j.val), w i
  have h (j : Fin m) (k : Fin 4) (hh : fresh j < ∑ i ∈ H.activeAt n j.val k, w i) :
      ∃ i ∈ H.activeAt n j.val k, H.born i = 0 := by
    by_contra! he
    refine hh.not_ge (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hw i))
    intro i hi
    obtain ⟨hp,hb,_,_⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero (he i hi),hb⟩,hp⟩
  refine ⟨fresh,fun _ => sum_nonneg fun i _ => hw i,
    (H.fresh_mass w hw n m).trans (H.prefix_mass w hw hc hs hcost n hn).1,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,hb⟩ := h j 0 (hj.trans_le (hc₀ j))
    exact hl j i hi hb
  · intro j hj
    obtain ⟨i,hi,hb⟩ := h j 2 (hj.trans_le (hc₂ j))
    exact hr j i hi hb

end Glass.MeetingOrder

