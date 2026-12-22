import Mode12
import Pay12

namespace Glass.New12.Births
open Initial12 Interaction12
variable {G : FrontHistory} {γ δ X : ℝ} {K : Set Point} {B m : ℕ}
  {z : Births G.N B} {u : Routing G.N}

/-- Local facts at the two solver branches. No rank assumption is
made at a crossing with an auxiliary front. -/
structure Cases (G : FrontHistory) (z : Births G.N B) (u : Routing G.N) (m : ℕ) : Prop where
  initial : ∀ j, 0 < z.fund 0 j → u.fam 0 j ≠ 3
  ordinary : ∀ k < G.N, (u.s k).a ≠ 3 → (u.s k).b ≠ 3 →
    ∀ j, 0 < z.fund (k+1) j →
      (u.fam (k+1) j = 3 ↔ m ≤ orderAt (G := G) z u k)
  crossing : ∀ k < G.N, (u.s k).a = 3 ∨ (u.s k).b = 3 →
    ∀ j, 0 < z.fund (k+1) j → Kept G u k j

variable (h : Record (G := G) z u γ δ X K) (p : Cases G z u m)
include h p

theorem Cases.older {k : ℕ} (hk : k ≤ G.N) {i : z.Key} (hi : z.time i ≤ k)
    (ha : (z.track u).kind i = 3) : m+1 ≤ (z.track u).cohort.rank i := by
  induction k generalizing i with
  | zero =>
    have ht := Nat.eq_zero_of_le_zero hi
    have hv := z.pos i
    unfold value at hv
    change u.fam (z.time i) (z.slot i) = 3 at ha
    rw [ht] at ha hv
    exact False.elim (p.initial _ hv ha)
  | succ k ih =>
    by_cases hb : z.time i ≤ k
    · exact ih (by omega) hb ha
    have he : z.time i = k+1 := by omega
    rw [(z.track u).cohort.rank_eq hk he]
    apply Nat.succ_le_succ
    change m ≤ orderAt (G := G) z u k
    have hq (j : ℕ) (hj : j < (G.b k).m) (hf : u.fam k j = 3) :
        m+1 ≤ (z.track u).cohort.lowest ((z.track u).cohort.level k) k j := by
      obtain ⟨l,hl⟩ := h.rows.occupied k (by omega) j hj
      obtain ⟨r,hr,hr'⟩ := (z.track u).cohort.parent (show k ≤ G.N by omega)
        (show ((z.track u).cohort.live k j).Nonempty from
          ⟨l,(z.track u).cohort.mem_live.mpr hl⟩)
      have hrk := ((z.track u).aligned (by omega) hr.1 hr.2.1).1
      rw [show (z.track u).loc k r = j from hr.2.2] at hrk
      exact (ih (by omega) hr.1 (hrk.trans hf)).trans_eq hr'
    have hj := h.pair k hk
    by_cases hl : (u.s k).a = 3
    · exact (Nat.le_succ _).trans ((hq _ (Nat.lt_trans (Nat.lt_succ_self _) hj)
        ((u.left k hk).trans hl)).trans (le_max_left _ _))
    by_cases hr : (u.s k).b = 3
    · exact (Nat.le_succ _).trans ((hq _ hj ((u.right k hk).trans hr)).trans (le_max_right _ _))
    have hv := z.pos i
    unfold value at hv
    change u.fam (z.time i) (z.slot i) = 3 at ha
    rw [he] at ha hv
    exact (p.ordinary k hk hl hr _ hv).mp ha

theorem Cases.mode : Mode G z u m := by
  refine ⟨p.initial,?_,?_,p.crossing⟩
  · intro k hk j hj hm ha
    obtain ⟨i,he,hs⟩ := z.make hk hj
    have hv : (z.track u).kind i = 3 := by
      change u.fam (z.time i) (z.slot i) = 3
      rw [he,hs,ha]
    have hg := p.older h hk he.le hv
    rw [(z.track u).cohort.rank_eq hk he] at hg
    exact hm.not_ge (Nat.le_of_succ_le_succ hg)
  · intro k hk j hj hm ha
    by_cases hx : (u.s k).a = 3 ∨ (u.s k).b = 3
    · exact p.crossing k hk hx j hj
    push Not at hx
    exact False.elim (ha ((p.ordinary k hk hx.1 hx.2 j hj).mpr hm))

end Glass.New12.Births
