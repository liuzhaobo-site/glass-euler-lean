import History12
namespace Glass.New12.Births
open Initial12 Evolution12 Interaction12
variable {G : FrontHistory} {γ δ X : ℝ} {K : Set Point} {B m : ℕ}
  {z : Births G.N B} {u : Routing G.N}

def Kept (G : FrontHistory) (u : Routing G.N) (k j : ℕ) :=
  ∃ l < (G.b k).m, 0 < u.keep k l ∧ (u.s k).shift l = j

/-- The simplified physical solver emits only an auxiliary correction.
At an auxiliary crossing all positive outputs are carried by old fronts. -/
structure Mode (G : FrontHistory) (z : Births G.N B) (u : Routing G.N) (m : ℕ) : Prop where
  initial : ∀ j, 0 < z.fund 0 j → u.fam 0 j ≠ 3
  exactRule : ∀ k < G.N, ∀ j, 0 < z.fund (k+1) j →
    orderAt (G := G) z u k < m → u.fam (k+1) j ≠ 3
  simpleRule : ∀ k < G.N, ∀ j, 0 < z.fund (k+1) j →
    m ≤ orderAt (G := G) z u k → u.fam (k+1) j ≠ 3 → Kept G u k j
  crossing : ∀ k < G.N, (u.s k).a = 3 ∨ (u.s k).b = 3 →
    ∀ j, 0 < z.fund (k+1) j → Kept G u k j

variable (h : Record (G := G) z u γ δ X K) (p : Mode G z u m)
include h p

theorem Mode.physical {k : ℕ} (hk : k ≤ G.N) {i : z.Key}
    (hb : z.time i ≤ k) (hp : 0 < (z.track u).weight i k)
    (hf : u.fam k ((z.track u).loc k i) ≠ 3) :
    (z.track u).Low m k ((z.track u).loc k i) := by
  let a := z.track u
  induction k generalizing i with
  | zero =>
    exact ⟨i,⟨hb,hp,rfl⟩,(a.cohort.rank_zero i (Nat.eq_zero_of_le_zero hb)).trans_le (Nat.zero_le _)⟩
  | succ k ih =>
    have carry (j : ℕ) (hj : Kept G u k j) (hf' : u.fam (k+1) j ≠ 3) : a.Low m (k+1) j := by
      obtain ⟨l,hl,hr,hs⟩ := hj
      obtain ⟨q,hq⟩ := h.rows.occupied k (by omega) l hl
      have e : a.loc k q = l := hq.2.2
      have hx := (u.moves k hk l hr).2.1
      rw [hs] at hx
      have hh : u.fam k (a.loc k q) ≠ 3 := by rw [e,← hx]; exact hf'
      have ht := ih (by omega) hq.1 hq.2.1 hh
      change a.Low m k (a.loc k q) at ht
      rw [e] at ht
      rw [← hs]
      exact a.persists hk ht hr
    by_cases hi : z.time i ≤ k
    · have ht : 0 < u.keep k (a.loc k i) := a.retained hk hi hp
      have eq : a.loc (k+1) i = (u.s k).shift (a.loc k i) := by
        change a.birth i ≤ k at hi
        simp only [Transfers.loc,site,ite_eq_left hi]; rfl
      exact carry _ ⟨a.loc k i,h.rows.valid (by omega) hi
        (hp.trans_le (a.decreasing i (Nat.le_succ _))),ht,eq.symm⟩ hf
    have he : z.time i = k+1 := by omega
    have e : (z.track u).loc (k+1) i = z.slot i := by
      change ¬a.birth i ≤ k at hi
      change a.loc (k+1) i = _
      simp only [Transfers.loc,site,ite_eq_right hi]; rfl
    rcases lt_or_ge (orderAt (G := G) z u k) m with ho|ho
    · refine ⟨i,⟨hb,hp,rfl⟩,?_⟩
      rw [a.cohort.rank_eq hk he]
      exact ho
    have hv := z.pos i
    unfold value at hv
    rw [he] at hv
    rw [e] at hf ⊢
    exact carry _ (p.simpleRule k hk _ hv ho hf) hf

theorem Mode.site {k : ℕ} (hk : k ≤ G.N) {j : ℕ} (hj : j < (G.b k).m)
    (hf : u.fam k j ≠ 3) :
    (z.track u).cohort.lowest ((z.track u).cohort.level k) k j ≤ m := by
  obtain ⟨i,hi⟩ := h.rows.occupied k hk j hj
  have he : (z.track u).loc k i = j := hi.2.2
  have lo := p.physical h hk hi.1 hi.2.1 (by rw [he]; exact hf)
  rw [he] at lo
  obtain ⟨l,hl,gl⟩ := lo
  rw [show (z.track u).cohort.rank l = (z.track u).cohort.level k l from
    (z.track u).cohort.stable hl.1 hk] at gl
  exact ((z.track u).cohort.low_le _ hl).trans gl

theorem Mode.policy : Policy G z u m := by
  refine ⟨p.initial,?_,?_⟩
  · intro k hk j hj ha
    exact le_of_not_gt fun ho => p.exactRule k hk j hj ho ha
  intro k hk ho
  apply p.crossing k hk
  by_contra! hn
  have hv := h.pair k hk
  apply ho.not_ge
  exact max_le (p.site h hk.le (Nat.lt_trans (Nat.lt_succ_self _) hv)
    (by rw [u.left k hk]; exact hn.1))
    (p.site h hk.le hv (by rw [u.right k hk]; exact hn.2))

end Glass.New12.Births
