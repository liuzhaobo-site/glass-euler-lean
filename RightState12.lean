import Ahead12
open Finset
noncomputable section
namespace Glass.Walk12.Chain
open New12 Initial12 Interaction12 Evolution12 Refine12 StartRow12
variable {γ δ ε C X D : ℝ} {K : Set Point} {B m : ℕ} {x : Chain}

theorem tail_norm {b : SlabData} (H : Box γ D ε K) (h : RowOK γ δ K b)
    (ht : b.p b.m = base γ) (j : Fin b.m) :
    ‖b.p (j.val+1)-base γ‖ ≤ (D+1) * (∑ l with j.val < l.val, size (b.f l)) := by
  let p (i : ℕ) := b.p (max (j.val+1) i)
  have he : (∑ i : Fin b.m, (p (i.val+1)-p i.val)) = base γ - b.p (j.val+1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => p (i+1)-p i),sum_range_sub]
    simp [p,ht]
  rw [norm_sub_rev,← he,sum_filter,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  have hD := H.lip.1
  by_cases hl : j.val < i.val
  · rw [ite_eq_left hl]
    simp only [p,max_eq_right (show j.val+1 ≤ i.val from hl),
      max_eq_right (show j.val+1 ≤ i.val+1 by omega)]
    have ha := (h i).1
    cases e : b.f i with
    | auxiliary z =>
      rw [e] at ha
      rw [ha.2.2.1,size,SliceFront.physicalMass,SliceFront.extra,zero_add]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
    | wave z k d =>
      rw [e] at ha
      rw [ha.2.1,size,SliceFront.physicalMass,SliceFront.extra,add_zero]
      exact (H.lip.2 k _ ha.2.2.1 d ha.2.2.2.2.1).trans
        (mul_le_mul_of_nonneg_right (lt_add_one D).le (abs_nonneg d))
  simp [p,hl,max_eq_left (show i.val ≤ j.val+1 by omega),
    max_eq_left (show i.val+1 ≤ j.val+1 by omega)]

theorem Base.ahead_state (h : x.Base γ δ ε C X K B) (H : Box γ D ε K)
    (sel : h.Selected m) (hc : 0 ≤ C) (hs : 8*C*mass (x.b 0) ≤ 1)
    (n : ℕ) (hn : n ≤ x.n) (j : Fin (x.b 0).m)
    (hj : family ((x.b 0).f j) = 2) (hp : 0 < h.labels.weight (h.key j) n)
    (l : Fin (x.b n).m) (hl : h.labels.loc n (h.key j) = l.val) :
    ‖(x.b n).p (l.val+1)-base γ‖ ≤ (D+1) *
      ((∑ i : Fin (x.b 0).m with j.val < i.val ∨ fam (x.b 0) i.val ≠ 2, size ((x.b 0).f i)) +
      8*C*acoustic (x.b 0)*mass (x.b 0)) := by
  have hd := H.lip.1
  obtain ⟨ha,hb⟩ := (h.rows n hn).tails
  have he := h.ahead sel hc hs n hn j hj hp
  rw [hl] at he
  exact (tail_norm H (h.rows n hn).legal (hb.trans ha) l).trans
    (mul_le_mul_of_nonneg_left he (by positivity))
end Glass.Walk12.Chain
