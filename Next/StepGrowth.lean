import Next.MeetingOrder
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.ODE.DiscreteGronwall

open Finset
namespace Glass.MeetingOrder

variable {ι : Type*} [DecidableEq ι] {N : ℕ} {L R : ℕ → Finset ι}

/-- Labels on the other incoming front, or none when the tracked label is absent. -/
def opposite (L R : ℕ → Finset ι) (i : ι) (n : ℕ) : Finset ι :=
  if i ∈ L n then R n else if i ∈ R n then L n else ∅

theorem mem_opposite (H : MeetingOrder ι N L R) {i j : ι} {n : ℕ} (hn : n < N) :
    j ∈ opposite L R i n ↔ (i ∈ L n ∧ j ∈ R n) ∨ (j ∈ L n ∧ i ∈ R n) := by
  by_cases hl : i ∈ L n
  · have hr : i ∉ R n := fun h => (lt_irrefl _ (H.incoming n hn i hl i h).2.2.2.2.1)
    simp [opposite,hl,hr]
  by_cases hr : i ∈ R n <;> simp [opposite,hl,hr]

theorem opposite_disjoint (H : MeetingOrder ι N L R) (i : ι) {a b : ℕ} (hb : b ≤ N) :
    Set.PairwiseDisjoint (↑(Ico a b)) (opposite L R i) := by
  have aux (m n : ℕ) (hm : m < N) (hn : n < N) (hmn : m < n) :
      Disjoint (opposite L R i m) (opposite L R i n) := by
    refine disjoint_left.mpr fun j hj hk => ?_
    rw [H.mem_opposite hm] at hj
    rw [H.mem_opposite hn] at hk
    rcases hj with ⟨hi,hj⟩|⟨hj,hi⟩
    · obtain ⟨h₁,h₂⟩ := H.once m hm n hn hmn i hi j hj
      exact hk.elim h₁ h₂
    · obtain ⟨h₁,h₂⟩ := H.once m hm n hn hmn j hj i hi
      exact hk.elim h₂ h₁
  intro m hm n hn hmn
  have hm' := (mem_Ico.mp hm).2.trans_le hb
  have hn' := (mem_Ico.mp hn).2.trans_le hb
  rcases lt_or_gt_of_ne hmn with h|h
  · exact aux m n hm' hn' h
  · exact (aux n m hn' hm' h).symm

/-- Opposing masses can be charged to the birth ledger once per opposing label. -/
theorem opposite_sum (H : MeetingOrder ι N L R) (i : ι) (w : ι → ℝ) (V : Finset ι)
    {a b : ℕ} (hb : b ≤ N) (hw : ∀ j, 0 ≤ w j)
    (hV : ∀ n ∈ Ico a b, opposite L R i n ⊆ V) :
    (∑ n ∈ Ico a b, ∑ j ∈ opposite L R i n, w j) ≤ ∑ j ∈ V, w j := by
  rw [← sum_biUnion (H.opposite_disjoint i (a := a) hb)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hw j)
  intro j hj
  obtain ⟨n,hn,h⟩ := mem_biUnion.mp hj
  exact hV n hn h

/-- Growth of the positive step carrying the tracked label between two event indices.
Only the initial strength needs a sign hypothesis for the estimate. -/
theorem step_growth (H : MeetingOrder ι N L R) (i : ι) (w : ι → ℝ) (V : Finset ι)
    (s : ℕ → ℝ) {a b : ℕ} {C : ℝ} (hab : a ≤ b) (hb : b ≤ N) (hw : ∀ j, 0 ≤ w j)
    (hV : ∀ n ∈ Ico a b, opposite L R i n ⊆ V) (hc : 0 ≤ C) (hs : 0 ≤ s a)
    (hstep : ∀ n ∈ Ico a b, i ∈ L n ∨ i ∈ R n →
      s (n+1) ≤ s n * (1+C*(∑ j ∈ opposite L R i n, w j)))
    (hquiet : ∀ n ∈ Ico a b, i ∉ L n → i ∉ R n → s (n+1) ≤ s n) :
    s b ≤ s a * Real.exp (C*(∑ j ∈ V, w j)) := by
  let m (n : ℕ) := ∑ j ∈ opposite L R i n, w j
  let c (n : ℕ) := if n < b then C*m n else 0
  let u (n : ℕ) := s (min n b)
  have hu : 0 ≤ u a := by simpa [u,min_eq_left hab] using hs
  have hrec (n : ℕ) (hn : a ≤ n) : u (n+1) ≤ (1+c n)*u n + 0 := by
    by_cases h : n < b
    · have hn' := mem_Ico.mpr ⟨hn,h⟩
      simp only [u,c,ite_eq_left h,min_eq_left (show n+1 ≤ b from h),min_eq_left h.le,
        add_zero,mul_comm (1+C*m n)]
      by_cases he : i ∈ L n ∨ i ∈ R n
      · exact hstep n hn' he
      obtain ⟨hl,hr⟩ := not_or.mp he
      simpa [m,opposite,hl,hr] using hquiet n hn' hl hr
    · have h' := le_of_not_gt h
      simp [u,c,h,min_eq_right h',min_eq_right (h'.trans (Nat.le_succ n))]
  have hcn (n : ℕ) (_ : a ≤ n) : 0 ≤ c n := by
    unfold c
    split
    · exact mul_nonneg hc (sum_nonneg fun j _ => hw j)
    · exact le_rfl
  have hg := discrete_gronwall (u := u) (c := c) (b := fun _ => 0)
    hu hrec hcn (fun _ _ => le_rfl) hab
  have hsum : (∑ n ∈ Ico a b, c n) ≤ C*(∑ j ∈ V, w j) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (H.opposite_sum i w V hb hw hV) hc)
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun n hn => ite_eq_left (mem_Ico.mp hn).2)
  simp only [u,min_self,min_eq_left hab,sum_const_zero,add_zero] at hg
  exact hg.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hs)

theorem step_growth_all [Fintype ι] (H : MeetingOrder ι N L R) (i : ι)
    (w : ι → ℝ) (s : ℕ → ℝ) {a b : ℕ} {C : ℝ}
    (hab : a ≤ b) (hb : b ≤ N) (hw : ∀ j, 0 ≤ w j) (hc : 0 ≤ C) (hs : 0 ≤ s a)
    (hstep : ∀ n ∈ Ico a b, i ∈ L n ∨ i ∈ R n →
      s (n+1) ≤ s n * (1+C*(∑ j ∈ opposite L R i n, w j)))
    (hquiet : ∀ n ∈ Ico a b, i ∉ L n → i ∉ R n → s (n+1) ≤ s n) :
    s b ≤ s a * Real.exp (C*(∑ j, w j)) :=
  H.step_growth i w univ s hab hb hw (fun _ _ => subset_univ _) hc hs hstep hquiet

end Glass.MeetingOrder
