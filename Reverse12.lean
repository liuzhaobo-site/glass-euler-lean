import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! §9.1 of the twelve-page version. All wave indices are one-based.
The point at index zero is unused. No hypothesis on a choice of ties is needed. -/
noncomputable section
namespace Glass.Reverse12
open Finset

def Gap (S : Finset ℝ) (a b : ℝ) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a < b ∧ ∀ x ∈ S, x ≤ a ∨ b ≤ x

def InsertRule (S : Finset ℝ) (x : ℝ) : Prop :=
  ∃ a b : ℝ, Gap S a b ∧ (∀ c d, Gap S c d → d - c ≤ b - a) ∧
    (b - a) / 3 ≤ x - a ∧ (b - a) / 3 ≤ b - x

theorem exists_gap {S : Finset ℝ} (hl : -1 ∈ S) (hr : 3 ∈ S)
    {u : ℝ} (hu : -1 ≤ u) (hu' : u < 3) :
    ∃ a b, Gap S a b ∧ a ≤ u ∧ u < b := by
  obtain ⟨a,ha,hmax⟩ := exists_max_image (S.filter (· ≤ u)) id
    ⟨-1,mem_filter.mpr ⟨hl,hu⟩⟩
  obtain ⟨b,hb,hmin⟩ := exists_min_image (S.filter (u < ·)) id
    ⟨3,mem_filter.mpr ⟨hr,hu'⟩⟩
  obtain ⟨ha,hau⟩ := mem_filter.mp ha
  obtain ⟨hb,hub⟩ := mem_filter.mp hb
  refine ⟨a,b,⟨ha,hb,hau.trans_lt hub,?_⟩,hau,hub⟩
  intro x hx
  rcases le_or_gt x u with h | h
  · exact Or.inl (hmax x (mem_filter.mpr ⟨hx,h⟩))
  · exact Or.inr (hmin x (mem_filter.mpr ⟨hx,h⟩))

theorem insert_exists {S : Finset ℝ} (hl : -1 ∈ S) (hr : 3 ∈ S) :
    ∃ x, InsertRule S x := by
  classical
  obtain ⟨c,d,hcd,_⟩ := exists_gap hl hr le_rfl (by norm_num)
  let P := (S ×ˢ S).filter (fun p => Gap S p.1 p.2)
  have hn : P.Nonempty :=
    ⟨(c,d),mem_filter.mpr ⟨mem_product.mpr ⟨hcd.1,hcd.2.1⟩,hcd⟩⟩
  obtain ⟨⟨a,b⟩,hab,hmax⟩ := exists_max_image P (fun p => p.2 - p.1) hn
  have hg : Gap S a b := (mem_filter.mp hab).2
  refine ⟨(a+b)/2,a,b,hg,?_,?_⟩
  · intro x y hxy
    exact hmax (x,y) (mem_filter.mpr ⟨mem_product.mpr ⟨hxy.1,hxy.2.1⟩,hxy⟩)
  · constructor <;> linarith [hg.2.2.1]

def points (z : ℕ → ℝ) (n : ℕ) : Finset ℝ :=
  (range n).image fun i => z (i+1)

theorem points_mem {z : ℕ → ℝ} {n : ℕ} {x : ℝ} :
    x ∈ points z n ↔ ∃ i, i < n ∧ z (i+1) = x := by
  simp [points]

theorem points_succ (z : ℕ → ℝ) (n : ℕ) :
    points z (n+1) = insert (z (n+1)) (points z n) := by
  simp [points,range_add_one]

structure Schedule (z : ℕ → ℝ) : Prop where
  first : z 1 = 3
  second : z 2 = -1
  step : ∀ n, 2 ≤ n → InsertRule (points z n) (z (n+1))

private def grow (pick : Finset ℝ → ℝ) : ℕ → Finset ℝ
  | 0 => {-1,3}
  | n+1 => insert (pick (grow pick n)) (grow pick n)

/-- The construction is possible for every number of principal waves simultaneously. -/
theorem schedule_exists : ∃ z, Schedule z := by
  classical
  have hall (S : Finset ℝ) : ∃ x, -1 ∈ S → 3 ∈ S → InsertRule S x := by
    by_cases h : -1 ∈ S ∧ 3 ∈ S
    · obtain ⟨x,hx⟩ := insert_exists h.1 h.2
      exact ⟨x,fun _ _ => hx⟩
    · exact ⟨0,fun h₁ h₂ => False.elim (h ⟨h₁,h₂⟩)⟩
  choose pick hp using hall
  let z : ℕ → ℝ := fun i =>
    if i = 1 then 3 else if i = 2 then -1 else pick (grow pick (i-3))
  have he (n : ℕ) : z (n+2+1) = pick (grow pick n) := by
    simp [z,show n+2+1 ≠ 2 by omega]
  have hz (n : ℕ) : points z (n+2) = grow pick n := by
    induction n with
    | zero => simp [points,z,grow,show (2:ℕ) = 1+1 by rfl,range_add_one]
    | succ n ih =>
      rw [show n+1+2 = n+2+1 by omega,points_succ,he,ih,grow]
  refine ⟨z,by simp [z],by simp [z],?_⟩
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 k,he]
  rw [← hz]
  apply hp
  · exact points_mem.mpr ⟨1,by omega,by simp [z]⟩
  · exact points_mem.mpr ⟨0,by omega,by simp [z]⟩


def Spaced (S : Finset ℝ) (d : ℝ) : Prop :=
  (∀ x ∈ S, -1 ≤ x ∧ x ≤ 3) ∧ (∀ x ∈ S, ∀ y ∈ S, x < y → d ≤ y-x)

theorem packing {S : Finset ℝ} {d : ℝ} (h : Spaced S d) (hn : S.Nonempty) :
    ((S.card : ℝ)-1)*d ≤ 4 := by
  suffices ∀ b : ℝ, (∀ x ∈ S, x ≤ b) → ((S.card : ℝ)-1)*d ≤ b+1 by
    simpa only [show (3:ℝ)+1=4 by norm_num] using this 3 (fun x hx => (h.1 x hx).2)
  induction S using Finset.induction_on_max with
  | empty => simp at hn
  | insert a S ha ih =>
    intro b hb
    have hua := hb a (mem_insert_self _ _)
    have hla := (h.1 a (mem_insert_self _ _)).1
    have hnot : a ∉ S := fun he => (lt_irrefl a) (ha a he)
    rw [card_insert_of_notMem hnot,Nat.cast_add,Nat.cast_one]
    rcases S.eq_empty_or_nonempty with hs | hs
    · rw [hs,card_empty,Nat.cast_zero]
      linarith
    · have hh : Spaced S d :=
        ⟨fun x hx => h.1 x (mem_insert_of_mem hx),
          fun x hx y hy => h.2 x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)⟩
      have hu (x) (hx : x ∈ S) : x ≤ a - d := by
        linarith [h.2 x (mem_insert_of_mem hx) a (mem_insert_self _ _) (ha x hx)]
      linarith [ih hh hs (a-d) hu]

theorem InsertRule.separated {S : Finset ℝ} {x u v d : ℝ}
    (hp : InsertRule S x) (hl : -1 ∈ S) (hr : 3 ∈ S)
    (hu : -1 ≤ u) (hu' : u < 3) (hwidth : 3*d ≤ v-u) (hd : 0 < d)
    (hmiss : ∀ y ∈ S, ¬(u ≤ y ∧ y ≤ v)) (hs : Spaced S d) :
    x ∉ S ∧ Spaced (insert x S) d := by
  obtain ⟨a,b,⟨ha,hb,_,hgap⟩,hmax,hx,hx'⟩ := hp
  obtain ⟨c,e,hce,hc,he⟩ := exists_gap hl hr hu hu'
  have hv : v < e := lt_of_not_ge fun h => hmiss e hce.2.1 ⟨he.le,h⟩
  have hwide : 3*d ≤ b-a := by linarith [hmax c e hce]
  have hstep (y : ℝ) (hy : y ∈ S) : d ≤ y-x ∨ d ≤ x-y := by
    rcases hgap y hy with h | h
    · right; linarith
    · left; linarith
  refine ⟨?_,?_,?_⟩
  · intro h
    rcases hstep x h with h | h <;> linarith
  · intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · constructor <;> linarith [(hs.1 a ha).1,(hs.1 b hb).2]
    · exact hs.1 y hy
  · intro y hy z hz h
    rcases mem_insert.mp hy with hyx | hyS <;> rcases mem_insert.mp hz with hzx | hzS
    · linarith
    · rcases hstep z hzS with h' | h' <;> linarith
    · rcases hstep y hyS with h' | h' <;> linarith
    · exact hs.2 y hyS z hzS h

/-- The first successful insertion still enjoys the spacing estimate, since
the miss hypothesis excludes only *earlier* waves. -/
theorem Schedule.prefix {z : ℕ → ℝ} (hz : Schedule z) {n : ℕ} (hn : 2 ≤ n)
    {u v d : ℝ} (hu : -1 ≤ u) (hu' : u < 3) (hwidth : 3*d ≤ v-u)
    (hd : 0 < d) (hd' : d ≤ 4)
    (hmiss : ∀ i, 1 ≤ i → i < n → ¬(u ≤ z i ∧ z i ≤ v)) :
    (points z n).card = n ∧ Spaced (points z n) d := by
  induction n,hn using Nat.le_induction with
  | base =>
    have he : points z 2 = {-1,3} := by
      rw [points_succ z 1,hz.second]
      simp [points,hz.first]
    rw [he]
    constructor
    · norm_num
    · constructor
      · intro x hx
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl | rfl <;> norm_num
      · intro x hx y hy h
        simp only [mem_insert,mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> linarith
  | succ n hn ih =>
    obtain ⟨hc,hs⟩ := ih (fun i hi hi' => hmiss i hi (by omega))
    have hl : -1 ∈ points z n := points_mem.mpr ⟨1,by omega,hz.second⟩
    have hr : 3 ∈ points z n := points_mem.mpr ⟨0,by omega,hz.first⟩
    have hprev (y) (hy : y ∈ points z n) : ¬(u ≤ y ∧ y ≤ v) := by
      obtain ⟨i,hi,rfl⟩ := points_mem.mp hy
      exact hmiss _ (by omega) (by omega)
    obtain ⟨ha,hb⟩ := (hz.step n hn).separated hl hr hu hu' hwidth hd hprev hs
    rw [points_succ,card_insert_of_notMem ha,hc]
    exact ⟨rfl,hb⟩

/-- Packing in [-1,3] gives the constant 96 even if a longest gap has
several possible choices and insertion is at a boundary of the middle third. -/
theorem Schedule.count {z : ℕ → ℝ} (hz : Schedule z) {n : ℕ} (hn : 2 ≤ n)
    {y θ : ℝ} (hy : -1/8 ≤ y) (hy' : y ≤ 9/8) (ht : 0 < θ) (ht' : θ ≤ 4)
    (hmiss : ∀ i, 1 ≤ i → i < n → ¬(y+θ/8 ≤ z i ∧ z i ≤ y+θ/4)) :
    ((n : ℝ)-1)*θ ≤ 96 := by
  obtain ⟨hc,hs⟩ := hz.prefix hn (u := y+θ/8) (v := y+θ/4) (d := θ/24)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hmiss
  have hp := packing hs ⟨3,points_mem.mpr ⟨0,by omega,hz.first⟩⟩
  rw [hc] at hp
  linarith

theorem Schedule.first_hit {z : ℕ → ℝ} (hz : Schedule z) {N : ℕ} (hN : 0 < N)
    {y θ : ℝ} (hy : -1/8 ≤ y) (hy' : y ≤ 9/8) (ht : 100/(N:ℝ) < θ) (ht' : θ ≤ 4) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ N ∧ y+θ/8 ≤ z h ∧ z h ≤ y+θ/4 ∧
      (h:ℝ) ≤ 1+96/θ ∧ ∀ i, 1 ≤ i → i < h → ¬(y+θ/8 ≤ z i ∧ z i ≤ y+θ/4) := by
  classical
  have hNp : (0:ℝ) < N := by exact_mod_cast hN
  have hθ : 0 < θ := lt_trans (by positivity) ht
  have hbig := (div_lt_iff₀ hNp).mp ht
  have hN' : 2 ≤ N := by
    by_contra! hf
    have he : N = 1 := by omega
    rw [he,Nat.cast_one] at hbig
    linarith
  let P (i : ℕ) := 1 ≤ i ∧ i ≤ N ∧ y+θ/8 ≤ z i ∧ z i ≤ y+θ/4
  have ex : ∃ i, P i := by
    by_contra! hp
    have hm := hz.count hN' hy hy' hθ ht' (fun i hi hi' h => hp i ⟨hi,hi'.le,h⟩)
    linarith
  let h := Nat.find ex
  obtain ⟨hh,hh',ha,hb⟩ := (show P h from Nat.find_spec ex)
  have hmiss (i) (hi : 1 ≤ i) (hi' : i < h) : ¬(y+θ/8 ≤ z i ∧ z i ≤ y+θ/4) :=
    fun hu => Nat.find_min ex hi' ⟨hi,hi'.le.trans hh',hu⟩
  refine ⟨h,hh,hh',ha,hb,?_,hmiss⟩
  have hh2 : 2 ≤ h := by
    by_contra! hf
    rw [show h = 1 by omega,hz.first] at hb
    linarith
  rw [← sub_le_iff_le_add',le_div_iff₀ hθ]
  exact hz.count hh2 hy hy' hθ ht' hmiss
/-- Expressions in (9.2). Y is the array of positions at one time. -/
def candidate (z Y : ℕ → ℝ) (x : ℝ) (i : ℕ) : ℝ :=
  z i + max (x - Y i) 0 / 8 - x

def raw {N : ℕ} (hN : 0 < N) (z Y : ℕ → ℝ) (x : ℝ) : ℝ :=
  (range N).inf' (nonempty_range_iff.mpr hN.ne') (fun i => candidate z Y x (i+1))

def theta {N : ℕ} (hN : 0 < N) (z Y : ℕ → ℝ) (x : ℝ) : ℝ :=
  min 4 (max (1/(N:ℝ)) (raw hN z Y x))

variable {N : ℕ} {hN : 0 < N} {z Y Y' : ℕ → ℝ} {x x' t : ℝ}

theorem raw_le (hN : 0 < N) {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ N) :
    raw hN z Y x ≤ candidate z Y x i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  exact inf'_le (fun j => candidate z Y x (j+1)) (mem_range.mpr (by omega : k < N))

theorem le_raw {a : ℝ} (h : ∀ i, 1 ≤ i → i ≤ N → a ≤ candidate z Y x i) :
    a ≤ raw hN z Y x := by
  apply le_inf'
  intro j hj
  have := mem_range.mp hj
  exact h _ (by omega) (by omega)

theorem theta_mono (h : ∀ i, 1 ≤ i → i ≤ N → candidate z Y x i ≤ candidate z Y' x' i) :
    theta hN z Y x ≤ theta hN z Y' x' := by
  exact min_le_min le_rfl (max_le_max le_rfl (le_raw fun i hi hi' =>
    (raw_le hN hi hi').trans (h i hi hi')))

theorem theta_vertical (h : ∀ i, 1 ≤ i → i ≤ N → Y' i ≤ Y i) :
    theta hN z Y x ≤ theta hN z Y' x := by
  apply theta_mono
  intro i hi hi'
  unfold candidate
  have := h i hi hi'
  gcongr

theorem theta_rightward (ht : 0 ≤ t) (hx : 3*t/4 ≤ x'-x)
    (h : ∀ i, 1 ≤ i → i ≤ N → Y i - Y' i ≤ 5*t/4) :
    theta hN z Y' x' ≤ theta hN z Y x := by
  apply theta_mono
  intro i hi hi'
  unfold candidate
  have hh : max (x' - Y' i) 0 ≤ max (x - Y i) 0 + 8*(x'-x) := by
    apply max_le
    · linarith [le_max_left (x-Y i) 0,h i hi hi']
    · linarith [le_max_right (x-Y i) 0]
  linarith

/-- (8.8) retaining half of the initial gap 32*(z h-z i) suffices
to identify the minimizing index before clipping. -/
theorem at_passage {h : ℕ} (hh : 1 ≤ h) (hh' : h ≤ N)
    (hgap : ∀ i, 1 ≤ i → i ≤ N → z i < z h → 16*(z h-z i) ≤ Y h-Y i) :
    raw hN z Y (Y h) = z h - Y h := by
  apply le_antisymm
  · simpa [candidate] using raw_le (x := Y h) (z := z) (Y := Y) hN hh hh'
  · apply le_raw
    intro i hi hi'
    unfold candidate
    rcases le_or_gt (z h) (z i) with hle | hlt
    · linarith [le_max_right (Y h - Y i) 0]
    · linarith [le_max_left (Y h - Y i) 0,hgap i hi hi' hlt]

theorem theta_candidate {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ N)
    (ht : 100/(N:ℝ) < theta hN z Y x) :
    theta hN z Y x ≤ candidate z Y x i := by
  have hNp : (0:ℝ) < N := by exact_mod_cast hN
  have hf : 1/(N:ℝ) < theta hN z Y x :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right (by norm_num) hNp.le) ht
  have hm : theta hN z Y x ≤ max (1/(N:ℝ)) (raw hN z Y x) := min_le_right _ _
  exact ((le_max_iff.mp hm).resolve_left hf.not_ge).trans (raw_le hN hi hi')

theorem Schedule.past {y : ℝ} (hz : Schedule z) (hy : -1/8 ≤ y) (hy' : y ≤ 9/8)
    (ht : 100/(N:ℝ) < theta hN z Y y) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ N ∧ 6*theta hN z Y y ≤ y-Y h ∧
      (theta hN z Y y)^2 ≤ 800*((z h-y)/(h:ℝ)) := by
  let θ := theta hN z Y y
  have ht' : θ ≤ 4 := min_le_left _ _
  have hθ : 0 < θ := lt_trans (by positivity) ht
  obtain ⟨h,hh,hh',ha,hb,hbound,_⟩ := hz.first_hit hN hy hy' ht ht'
  have hp : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  refine ⟨h,hh,hh',?_,?_⟩
  · have hc := theta_candidate hh hh' ht
    unfold candidate at hc
    rcases le_total (y - Y h) 0 with hle | hle
    · rw [max_eq_right hle] at hc
      linarith
    · rw [max_eq_left hle] at hc
      linarith
  · have h1 : ((h:ℝ)-1)*θ ≤ 96 := (le_div_iff₀ hθ).mp
      (by linarith : (h:ℝ)-1 ≤ 96/θ)
    have h2 : (h:ℝ)*θ ≤ 100 := by linarith
    rw [← mul_div_assoc,le_div_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_right h2 hθ.le]

/-- Algebra of (9.1), (9.2), (9.6). The variable σ is √c₀ and A is the
sum of the mesh weights. The only estimate used here is A ≤ C*M². -/
theorem allocation {b σ A C d h W : ℝ} (hb : 0 < b) (hs : 0 < σ) (hh : 0 < h)
    (ha : 0 ≤ A) (hw : 0 ≤ W) (hsum : A ≤ C*(σ*b^3)^2) :
    let M := σ*b^3
    let m := M*(max d 0)^8*W / (h^2*(M^2+A))
    (max d 0 / h)^8 * W ≤ (1+C)*σ*((b/h^2)^3*m) := by
  intro M m
  have hp : 0 < M^2+A := by unfold M; positivity
  have he : σ*((b/h^2)^3*m) = ((max d 0 / h)^8 * W) * (M^2/(M^2+A)) := by
    unfold m
    field_simp
    unfold M
    ring
  rw [mul_assoc (1+C),he]
  have h1 : 1 ≤ (1+C)*(M^2/(M^2+A)) := by
    rw [← mul_div_assoc,le_div_iff₀ hp]
    change A ≤ C*M^2 at hsum
    linarith
  calc
    _ ≤ ((max d 0 / h)^8 * W) * ((1+C)*(M^2/(M^2+A))) :=
      le_mul_of_one_le_right (by positivity) h1
    _ = _ := by ring

/-- Pointwise conclusion from both inequalities in (9.6). The two constants
may differ. The small-θ case is a pointwise bound before integration. -/
theorem Schedule.cut_bound {y ω D q W K J σ : ℝ} (hz : Schedule z)
    (hy : -1/8 ≤ y) (hy' : y ≤ 9/8) (hw : 0 < ω) (hW : 0 ≤ W) (hK : 0 ≤ K)
    (hcut : ω*|D| ≤ K*W*(theta hN z Y y)^16)
    (hpaid : ∀ i, 1 ≤ i → i ≤ N → 6*theta hN z Y y ≤ y-Y i →
      (max (z i-y) 0/(i:ℝ))^8 * W ≤ J*σ*(ω*q)) :
    (100/(N:ℝ) < theta hN z Y y → |D| ≤ (K*800^8*J)*σ*q) ∧
    (theta hN z Y y ≤ 100/(N:ℝ) → ω*|D| ≤ K*W*(100/(N:ℝ))^16) := by
  constructor
  · intro ht
    obtain ⟨i,hi,hi',hp,hd⟩ := hz.past hy hy' ht
    have hp' : 0 ≤ (i:ℝ) := by positivity
    have hd' := hd.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_max_left _ 0) hp') (by norm_num : (0:ℝ) ≤ 800))
    have hpow := pow_le_pow_left₀ (sq_nonneg _) hd' 8
    rw [← pow_mul, mul_pow] at hpow
    apply le_of_mul_le_mul_left _ hw
    calc
      _ ≤ _ := hcut
      _ ≤ K*W*(800^8*(max (z i-y) 0/(i:ℝ))^8) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = K*800^8*((max (z i-y) 0/(i:ℝ))^8*W) := by ring
      _ ≤ K*800^8*(J*σ*(ω*q)) := mul_le_mul_of_nonneg_left (hpaid i hi hi' hp) (by positivity)
      _ = _ := by ring
  · intro ht
    have hn : 0 ≤ theta hN z Y y := le_min (by norm_num) (le_max_of_le_left (by positivity))
    exact hcut.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn ht _) (by positivity))




def targetMass (b σ A W y : ℝ) (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  let M := σ*b^3
  M*(max (z i-y) 0)^8*W / ((i:ℝ)^2*(M^2+A))

/-- The paid-passage input uses the actual assigned masses, including
zero masses for points to the left of the cell. No lower bound on W is needed. -/
theorem Schedule.cut_from_masses {y ω D q W K L σ b A C : ℝ} (hz : Schedule z)
    (hy : -1/8 ≤ y) (hy' : y ≤ 9/8) (hw : 0 < ω) (hW : 0 ≤ W) (hK : 0 ≤ K)
    (hb : 0 < b) (hs : 0 < σ) (ha : 0 ≤ A) (hc : 0 ≤ C) (hsum : A ≤ C*(σ*b^3)^2)
    (hcut : ω*|D| ≤ K*W*(theta hN z Y y)^16)
    (hlower : ∀ i, 1 ≤ i → i ≤ N → 6*theta hN z Y y ≤ y-Y i →
      (b/(i:ℝ)^2)^3 * targetMass b σ A W y z i ≤ L*(ω*q)) :
    (100/(N:ℝ) < theta hN z Y y → |D| ≤ (K*800^8*((1+C)*L))*σ*q) ∧
    (theta hN z Y y ≤ 100/(N:ℝ) → ω*|D| ≤ K*W*(100/(N:ℝ))^16) := by
  apply hz.cut_bound hy hy' hw hW hK hcut
  intro i hi hi' hp
  have hip : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  refine (allocation (d := z i-y) hb hs hip ha hW hsum).trans ?_
  refine (mul_le_mul_of_nonneg_left (hlower i hi hi' hp)
    (show 0 ≤ (1+C)*σ by positivity)).trans_eq ?_
  ring

/-- The first principal wave (z₁ = 3) pays the prescribed terminal drop,
provided the lower bound in the first half of (9.6) reaches the terminal time. -/
theorem Schedule.terminal_drop {y ω q W₀ W L σ b A C : ℝ} (hz : Schedule z)
    (hy : y ≤ 9/8) (hW : 0 ≤ W) (hbase : W₀ ≤ W) (hq : 0 ≤ ω*q)
    (hb : 0 < b) (hs : 0 < σ) (ha : 0 ≤ A) (hc : 0 ≤ C) (hsum : A ≤ C*(σ*b^3)^2)
    (hsmall : (1+C)*σ*L ≤ 1)
    (hlower : b^3 * targetMass b σ A W y z 1 ≤ L*(ω*q)) :
    W₀ ≤ ω*q := by
  have he := allocation (d := z 1-y) hb hs (by norm_num : (0:ℝ)<1) ha hW hsum
  have hd : 1 ≤ max (z 1-y) 0 := le_max_of_le_left (by linarith [hz.first])
  have h1 : 1 ≤ max (z 1-y) 0 ^ 8 := one_le_pow₀ hd
  unfold targetMass at hlower
  simp only [Nat.cast_one,one_pow,one_mul] at hlower
  simp only [one_pow,one_mul,div_one] at he
  calc
    _ ≤ W := hbase
    _ ≤ _ := le_mul_of_one_le_left hW h1
    _ ≤ _ := he
    _ ≤ (1+C)*σ*(L*(ω*q)) := mul_le_mul_of_nonneg_left hlower (by positivity)
    _ = ((1+C)*σ*L)*(ω*q) := by ring
    _ ≤ _ := mul_le_of_le_one_left hq hsmall

end Glass.Reverse12
