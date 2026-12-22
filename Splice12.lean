import Next.EventBound
import Next.PrefixMass
import Next.GenerationCharge
import Mathlib.Tactic.Linarith

namespace Glass.New12

/-- Replace sites k and k+1 by w outgoing sites. The two slots refer
only to surviving portions. A vanished input needs no outgoing slot. -/
structure Splice where
  k : ℕ
  w : ℕ
  left : ℕ
  right : ℕ
  a : Fin 4
  b : Fin 4
  approach : b ≤ a
  moving : a ≠ 1 ∨ b ≠ 1
  sorted : right ≤ left
  merge : a = b → left = right

namespace Splice
variable (s : Splice)

def shift (i : ℕ) : ℕ :=
  if i < s.k then i else if i = s.k then s.k+s.left else
    if i = s.k+1 then s.k+s.right else i-2+s.w

def fits (i : ℕ) : Prop :=
  (i = s.k → s.left < s.w) ∧ (i = s.k+1 → s.right < s.w)

theorem reversal {i j : ℕ} (h : i < j) (hi : s.fits i)
    (hr : s.shift j < s.shift i) : i = s.k ∧ j = s.k+1 := by
  unfold shift at hr
  unfold fits at hi
  split_ifs at hr <;> omega

theorem after : s.shift (s.k+1) ≤ s.shift s.k ∧
    (s.a = s.b → s.shift s.k = s.shift (s.k+1)) := by
  simp only [shift, Nat.not_lt.mpr (Nat.le_succ _), lt_self_iff_false,
    Nat.succ_ne_self, ite_false, ite_true, Nat.add_le_add_iff_left, Nat.add_left_cancel_iff]
  exact ⟨s.sorted,s.merge⟩

end Splice

variable {ι : Type*} [Fintype ι]

/-- A birth site is read once, at the instant the new portion appears.
Subsequent positions are computed from local splices alone. -/
def site (s : ℕ → Splice) (birth start : ι → ℕ) : ℕ → ι → ℕ
  | 0, i => start i
  | n+1, i => if birth i ≤ n then (s n).shift (site s birth start n i) else start i

omit [Fintype ι] in
theorem site_birth (s : ℕ → Splice) (birth start : ι → ℕ) (i : ι) :
    site s birth start (birth i) i = start i := by
  cases e : birth i with
  | zero => rfl
  | succ n => simp [site,e]

def occupants (s : ℕ → Splice) (birth death start : ι → ℕ) (n j : ℕ) :=
  Finset.univ.filter fun i => birth i ≤ n ∧ n < death i ∧ site s birth start n i = j

structure Trace (ι : Type*) (N : ℕ) where
  s : ℕ → Splice
  birth : ι → ℕ
  death : ι → ℕ
  start : ι → ℕ
  family : ι → Fin 4
  left : ∀ n < N, ∀ i, birth i ≤ n → n < death i →
    site s birth start n i = (s n).k → family i = (s n).a
  right : ∀ n < N, ∀ i, birth i ≤ n → n < death i →
    site s birth start n i = (s n).k+1 → family i = (s n).b
  valid : ∀ n < N, ∀ i, birth i ≤ n → n+1 < death i →
    (s n).fits (site s birth start n i)

namespace Trace
variable {N : ℕ} (t : Trace ι N)

def L (n : ℕ) := occupants t.s t.birth t.death t.start n (t.s n).k
def R (n : ℕ) := occupants t.s t.birth t.death t.start n ((t.s n).k+1)

def order : MeetingOrder ι N t.L t.R where
  family := t.family
  born := t.birth
  died := t.death
  pos := site t.s t.birth t.start
  incoming := by
    intro n hn i hi j hj
    obtain ⟨h₁,h₂,h₃⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨h₄,h₅,h₆⟩ := (Finset.mem_filter.mp hj).2
    rw [t.left n hn i h₁ h₂ h₃,t.right n hn j h₄ h₅ h₆,h₃,h₆]
    exact ⟨h₁,h₂,h₄,h₅,Nat.lt_succ_self _,(t.s n).approach,(t.s n).moving⟩
  outgoing := by
    intro n hn i hi j hj _ _
    obtain ⟨h₁,h₂,h₃⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨h₄,h₅,h₆⟩ := (Finset.mem_filter.mp hj).2
    rw [site,site,ite_eq_left h₁,ite_eq_left h₄,t.left n hn i h₁ h₂ h₃,t.right n hn j h₄ h₅ h₆,h₃,h₆]
    exact (t.s n).after
  noSplit := by
    intro n _ i j hi hj _ _ he
    rw [site,site,ite_eq_left hi,ite_eq_left hj,he]
  flip := by
    intro n hn i j hi hj di dj h hr
    rw [site,site,ite_eq_left hj,ite_eq_left hi] at hr
    obtain ⟨hl,hr'⟩ := (t.s n).reversal h (t.valid n hn i hi di) hr
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,by omega,hl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,by omega,hr'⟩⟩



open Finset
variable [DecidableEq ι]

/-- Prefix certificate. The set P counts representatives, independently
of the partition of a physical front into mass labels. -/
def Cutoff (I J m : ℕ) : Prop :=
  ∃ (P : Finset ι) (g : ι → ℕ),
    (P.filter (fun i => t.birth i = 0)).card ≤ I ∧
    (∀ i ∈ P, t.birth i ≠ 0 → ∃ k < N, t.birth i = k+1 ∧
      (∃ l ∈ t.L k, l ∈ P ∧ g l < g i) ∧ (∃ j ∈ t.R k, j ∈ P ∧ g j < g i)) ∧
    (∀ k < N, (P.filter (fun i => t.birth i = k+1)).card ≤ J) ∧
    ∀ k < N, (∃ l ∈ t.L k, l ∈ P ∧ g l ≤ m) ∧ (∃ j ∈ t.R k, j ∈ P ∧ g j ≤ m)

theorem count {I J m : ℕ} (h : t.Cutoff I J m) :
    N ≤ (MeetingOrder.markerBound I J m)^2 := by
  obtain ⟨P,g,hi,hn,hc,hm⟩ := h
  exact t.order.event_bound P g I J m hi hn hc hm

theorem interaction (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) {C : ℝ} (hc : 0 ≤ C)
    (hs : 8*C*(∑ i with t.birth i = 0, w i) ≤ 1)
    (hcost : ∀ k < N, (∑ i with t.birth i = k+1, w i) ≤
      C * (∑ i ∈ t.L k, w i) * (∑ j ∈ t.R k, w j)) :
    let V := ∑ i with t.birth i = 0, w i
    let A := ∑ i with t.birth i = 0 ∧ t.family i ≠ 1, w i
    ∀ n ≤ N, (∑ i with t.birth i ≤ n, w i) - V +
      (∑ k ∈ range n, (∑ i ∈ t.L k, w i) * (∑ j ∈ t.R k, w j)) ≤
      8*(C+1)*A*V := by
  intro V A n hn
  have hV : t.order.stock w 0 = V := by simp [MeetingOrder.stock,order,V]
  have hA : t.order.moving w 0 = A := by simp [MeetingOrder.moving,order,A]
  have h := t.order.prefix_mass w hw hc (by rwa [hV]) hcost n hn
  rw [hV,hA] at h
  exact (add_le_add h.1 h.2.2).trans_eq (by ring)

end Trace

/-- The label type may change at every extension. A uniform bound on
finite prefixes rules out an infinite sequence of binary resolutions. -/
theorem terminate {I J m : ℕ}
    (P : ∀ n : ℕ, ∀ ι : Type, [Fintype ι] → Trace ι n → Prop)
    (done : ∀ n : ℕ, ∀ ι : Type, [Fintype ι] → Trace ι n → Prop)
    (start : ∃ (ι : Type) (_ : Fintype ι) (t : Trace ι 0), P 0 ι t)
    (cert : ∀ n ι [Fintype ι] [DecidableEq ι] (t : Trace ι n), P n ι t → t.Cutoff I J m)
    (step : ∀ n ι [Fintype ι] (t : Trace ι n), P n ι t → ¬ done n ι t →
      ∃ (ι' : Type) (_ : Fintype ι') (u : Trace ι' (n+1)), P (n+1) ι' u) :
    ∃ n ≤ (MeetingOrder.markerBound I J m)^2,
      ∃ (ι : Type) (_ : Fintype ι) (t : Trace ι n), P n ι t ∧ done n ι t := by
  classical
  by_contra! H
  have grow (n : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (t : Trace ι n), P n ι t := by
    induction n with
    | zero => exact start
    | succ n ih =>
      obtain ⟨α,hα,t,ht⟩ := ih
      exact step n α t ht (H n (t.count (cert n α t ht)) α hα t ht)
  obtain ⟨α,hα,t,ht⟩ := grow ((MeetingOrder.markerBound I J m)^2+1)
  exact (Nat.not_succ_le_self _) (t.count (cert _ α t ht))

end Glass.New12
