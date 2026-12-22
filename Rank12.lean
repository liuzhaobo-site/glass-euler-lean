import Rows12

namespace Glass.New12.Cohort
open Finset
noncomputable section
variable {ι : Type} [Fintype ι] {N : ℕ} (h : Cohort ι N)
open Classical in
def live (k j : ℕ) := univ.filter (h.Present k j)

theorem mem_live {k j : ℕ} {i : ι} : i ∈ h.live k j ↔ h.Present k j i := by
  classical
  simp [live]

def lowest (g : ι → ℕ) (k j : ℕ) :=
  if he : (h.live k j).Nonempty then (h.live k j).inf' he g
  else 0

theorem low_le (g : ι → ℕ) {k j i} (hp : h.Present k j i) :
    h.lowest g k j ≤ g i := by
  have hmem := h.mem_live.mpr hp
  rw [lowest,dite_eq_left (show (h.live k j).Nonempty from ⟨i,hmem⟩)]
  exact inf'_le g hmem

theorem low_at (g : ι → ℕ) {k j} (he : (h.live k j).Nonempty) :
    ∃ i, h.Present k j i ∧ g i = h.lowest g k j := by
  obtain ⟨i,hi,hm⟩ := exists_mem_eq_inf' he g
  exact ⟨i,h.mem_live.mp hi,by rw [lowest,dite_eq_left he]; exact hm.symm⟩

def level : ℕ → ι → ℕ
  | 0, _ => 0
  | k+1, i => if h.birth i = k+1 then
      max (h.lowest (level k) k (h.s k).k) (h.lowest (level k) k ((h.s k).k+1)) + 1
    else level k i

def rank := h.level N

theorem stable {k n : ℕ} {i : ι} (hb : h.birth i ≤ k) (hn : k ≤ n) :
    h.level n i = h.level k i := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hkn ih => rw [level,ite_eq_right (show h.birth i ≠ n+1 by omega),ih]

theorem rank_zero (i : ι) (hi : h.birth i = 0) : h.rank i = 0 :=
  h.stable hi.le (Nat.zero_le N)

theorem rank_eq {k : ℕ} (hk : k < N) {i : ι} (hi : h.birth i = k+1) :
    h.rank i = max (h.lowest (h.level k) k (h.s k).k)
      (h.lowest (h.level k) k ((h.s k).k+1)) + 1 := by
  unfold rank
  rw [h.stable hi.le hk,level,ite_eq_left hi]

theorem rank_growth (k : ℕ) (hk : k < N) (i : ι) (hi : h.birth i = k+1)
    (l : ι) (hl : h.Present k (h.s k).k l) (r : ι) (hr : h.Present k ((h.s k).k+1) r) :
    h.rank i ≤ max (h.rank l) (h.rank r) + 1 := by
  rw [h.rank_eq hk hi]
  unfold rank
  rw [h.stable hl.1 hk.le,h.stable hr.1 hk.le]
  exact Nat.succ_le_succ (max_le_max (h.low_le _ hl) (h.low_le _ hr))

end
end Glass.New12.Cohort
namespace Glass.New12.Cohort
variable {ι : Type} [Fintype ι] {N : ℕ} (h : Cohort ι N)

theorem parent {k j : ℕ} (hk : k ≤ N) (he : (h.live k j).Nonempty) :
    ∃ i, h.Present k j i ∧ h.rank i = h.lowest (h.level k) k j := by
  obtain ⟨i,hi,hg⟩ := h.low_at (h.level k) he
  exact ⟨i,hi,(h.stable hi.1 hk).trans hg⟩

theorem exists_low {k j : ℕ} {d : ℕ} (hk : k ≤ N) (he : (h.live k j).Nonempty)
    (hd : h.lowest (h.level k) k j ≤ d) : ∃ i, h.Present k j i ∧ h.rank i ≤ d := by
  obtain ⟨i,hi,hg⟩ := h.parent hk he
  exact ⟨i,hi,hg.trans_le hd⟩

theorem bounded [DecidableEq ι] (d B : ℕ) (offset : ℕ → ℕ)
    (slots : ∀ i, h.rank i ≤ d → h.start i ∈ Set.Ico (offset (h.birth i)) (offset (h.birth i)+B))
    (live : ∀ k < N, ∀ j, j = (h.s k).k ∨ j = (h.s k).k+1 →
      (h.live k j).Nonempty ∧ h.lowest (h.level k) k j ≤ d) :
    h.trace.Cutoff (B*(d+1)) (B*(d+1)) d := by
  apply h.cutoff h.rank d B offset slots
  · intro k hk i hi _
    obtain ⟨l,hl,gl⟩ := h.parent hk.le (live k hk _ (.inl rfl)).1
    obtain ⟨r,hr,gr⟩ := h.parent hk.le (live k hk _ (.inr rfl)).1
    rw [h.rank_eq hk hi]
    exact ⟨⟨l,hl,by omega⟩,r,hr,by omega⟩
  · intro k hk
    exact ⟨h.exists_low hk.le (live k hk _ (.inl rfl)).1 (live k hk _ (.inl rfl)).2,
      h.exists_low hk.le (live k hk _ (.inr rfl)).1 (live k hk _ (.inr rfl)).2⟩

end Glass.New12.Cohort

namespace Glass.New12.Transfers
variable {ι : Type} [Fintype ι] {N : ℕ} (a : Transfers ι N)

def Low (d k j : ℕ) :=
  ∃ i, a.cohort.Present k j i ∧ a.cohort.rank i ≤ d

theorem persists {d k j : ℕ} (hk : k < N) (hl : a.Low d k j) (hp : 0 < a.keep k j) :
    a.Low d (k+1) ((a.s k).shift j) := by
  obtain ⟨i,⟨hb,hm,hs⟩,hg⟩ := hl
  change a.birth i ≤ k at hb
  change 0 < a.weight i k at hm
  change a.loc k i = j at hs
  refine ⟨i,⟨hb.trans (Nat.le_succ _),?_,?_⟩,hg⟩
  · change 0 < a.weight i (k+1)
    rw [weight,ite_eq_left hk,ite_eq_left hb,hs]
    exact mul_pos hp hm
  · change a.loc (k+1) i = _
    simp only [loc,site,ite_eq_left hb,show site a.s a.birth a.start k i = j from hs]

/-- At the cutoff a correction of higher generation can be added to
an inherited front. It need not furnish a new representative. -/
def Covered (d : ℕ) : Prop :=
  ∀ k < N, ∀ i, a.birth i = k+1 → 0 < a.amount i →
    (a.cohort.lowest (a.cohort.level k) k (a.s k).k < d ∧
      a.cohort.lowest (a.cohort.level k) k ((a.s k).k+1) < d) ∨
    ∃ l, a.cohort.Present k (a.loc k l) l ∧ 0 < a.keep k (a.loc k l) ∧
      (a.s k).shift (a.loc k l) = a.start i

theorem all_low {d : ℕ} (hc : a.Covered d) {k : ℕ} (hk : k ≤ N)
    {i : ι} (hb : a.birth i ≤ k) (hp : 0 < a.weight i k) :
    a.Low d k (a.loc k i) := by
  induction k generalizing i with
  | zero => exact ⟨i,⟨hb,hp,rfl⟩,(a.cohort.rank_zero i (Nat.eq_zero_of_le_zero hb)).trans_le (Nat.zero_le _)⟩
  | succ k ih =>
    by_cases hi : a.birth i ≤ k
    · have hl := ih (by omega) hi (hp.trans_le (a.decreasing i (Nat.le_succ _)))
      have eq : a.loc (k+1) i = (a.s k).shift (a.loc k i) := by simp [loc,site,hi]
      rw [eq]
      exact a.persists hk hl (a.retained hk hi hp)
    · have he : a.birth i = k+1 := by omega
      have hv : a.loc (k+1) i = a.start i := by simp [loc,site,hi]
      rcases hc k hk i he ((a.unpaid i he.ge) ▸ hp) with h|⟨l,hl,hp',he'⟩
      · refine ⟨i,⟨hb,hp,rfl⟩,?_⟩
        rw [a.cohort.rank_eq hk he]
        exact Nat.succ_le_of_lt (max_lt h.1 h.2)
      · rw [hv,← he']
        exact a.persists hk (ih (by omega) hl.1 hl.2.1) hp'

end Glass.New12.Transfers

namespace Glass.New12.Transfers
open Interaction12 Initial12 Finset
variable {ι : Type} [Fintype ι] {G : FrontHistory}
  {a : Transfers ι G.N} {γ δ X : ℝ} {K : Set Point}
  (h : Rows G a γ δ X K)

include h in
theorem Rows.occupied (k : ℕ) (hk : k ≤ G.N) (j : ℕ) (hj : j < (G.b k).m) :
    ∃ i, a.cohort.Present k j i := by
  have hp : 0 < a.cohort.row k j := by
    rw [h.read k hk,atSite,dite_eq_left hj]
    exact (h.legal k hk ⟨j,hj⟩).2.2.2
  by_contra hem
  apply hp.not_ge
  unfold Cohort.row
  apply Finset.sum_nonpos
  intro i hi
  obtain ⟨hb,hs⟩ := (mem_filter.mp hi).2
  exact le_of_not_gt fun hw => hem ⟨i,hb,hw,hs⟩

include h in
theorem Rows.front_low {d : ℕ} (hc : a.Covered d)
    (k : ℕ) (hk : k ≤ G.N) (j : ℕ) (hj : j < (G.b k).m) :
    (a.cohort.live k j).Nonempty ∧ a.cohort.lowest (a.cohort.level k) k j ≤ d := by
  obtain ⟨i,hi⟩ := h.occupied k hk j hj
  have lo := a.all_low hc hk hi.1 hi.2.1
  rw [show a.loc k i = j from hi.2.2] at lo
  obtain ⟨l,hl,gl⟩ := lo
  rw [show a.cohort.rank l = a.cohort.level k l from a.cohort.stable hl.1 hk] at gl
  exact ⟨⟨i,a.cohort.mem_live.mpr hi⟩,(a.cohort.low_le _ hl).trans gl⟩

include h in
theorem Rows.cert [DecidableEq ι] {d B : ℕ} (hc : a.Covered d)
    (offset : ℕ → ℕ)
    (slots : ∀ i, a.start i ∈ Set.Ico (offset (a.birth i)) (offset (a.birth i)+B))
    (pair : ∀ k < G.N, (a.s k).k+1 < (G.b k).m) :
    a.cohort.trace.Cutoff (B*(d+1)) (B*(d+1)) d := by
  refine a.cohort.bounded d B offset (fun i _ => slots i) ?_
  intro k hk j hj
  apply h.front_low hc k hk.le
  change j = (a.s k).k ∨ j = (a.s k).k+1 at hj
  have := pair k hk
  omega

end Glass.New12.Transfers
