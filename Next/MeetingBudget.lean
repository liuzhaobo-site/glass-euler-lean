import Next.MeetingOrder
import Next.MeetingSum
import Next.MassClosure
import Mathlib.Data.Fintype.Basic

open Finset
noncomputable section
namespace Glass.MeetingOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} {L R : ℕ → Finset ι}

def stock (H : MeetingOrder ι N L R) (w : ι → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => H.born i ≤ n), w i

def moving (H : MeetingOrder ι N L R) (w : ι → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => H.born i ≤ n ∧ H.family i ≠ 1), w i

variable (H : MeetingOrder ι N L R) (w : ι → ℝ)

theorem moving_le (hw : ∀ i, 0 ≤ w i) (n : ℕ) :
    H.moving w n ≤ H.stock w n ∧
    H.moving w n ≤ H.moving w 0 + (H.stock w n - H.stock w 0) := by
  constructor
  · exact sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩)
      (fun i _ _ => hw i)
  have hA : univ.filter (fun i => H.born i ≤ 0 ∧ H.family i ≠ 1) ⊆
      univ.filter (fun i => H.born i ≤ n ∧ H.family i ≠ 1) :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1.trans (Nat.zero_le _),
      (mem_filter.mp hi).2.2⟩
  have hV : univ.filter (fun i => H.born i ≤ 0) ⊆
      univ.filter (fun i => H.born i ≤ n) :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans (Nat.zero_le _)⟩
  unfold moving stock
  rw [← sub_le_iff_le_add',← sum_sdiff_eq_sub hA,← sum_sdiff_eq_sub hV]
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hw i)
    intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    obtain ⟨hm,hb,hf⟩ := mem_filter.mp a
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hm,hb⟩,
      fun h => b (mem_filter.mpr ⟨hm,(mem_filter.mp h).2,hf⟩)⟩

theorem prefix_charge (hw : ∀ i, 0 ≤ w i) (n : ℕ) (hn : n < N) :
    (∑ k ∈ range (n+1), (∑ i ∈ L k, w i) * (∑ j ∈ R k, w j)) ≤
      2 * H.moving w n * H.stock w n := by
  unfold moving stock
  apply meeting_sum _ _ _ _ _ _ hw
  · intro k hk i hi j hj
    obtain ⟨bi,_,bj,_,_,_,hm⟩ := H.incoming k (by omega) i hi j hj
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨by omega,by omega,hm.imp (fun h => ⟨by omega,h⟩) (fun h => ⟨by omega,h⟩)⟩
  · intro a ha b hb hab i hi j hj hl hr
    exact (H.once a (by omega) b (by omega) hab i hi j hj).1 ⟨hl,hr⟩

end Glass.MeetingOrder

