import Next.PrefixMass
import Mathlib.Tactic.Linarith

open Finset
namespace Glass.MeetingOrder

variable {ι : Type*} {N : ℕ} {L R : ℕ → Finset ι}

def restrictEvents (H : MeetingOrder ι N L R) (n : ℕ) (hn : n ≤ N) :
    MeetingOrder ι n L R where
  family := H.family
  born := H.born
  died := H.died
  pos := H.pos
  incoming k h := H.incoming k (h.trans_le hn)
  outgoing k h := H.outgoing k (h.trans_le hn)
  noSplit k h := H.noSplit k (h.trans_le hn)
  flip k h := H.flip k (h.trans_le hn)

variable [Fintype ι] [DecidableEq ι]

/-- The local solver only needs to work up to double the initial total.
The prefix argument then supplies that range before every event. -/
theorem small_cost (H : MeetingOrder ι N L R) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {C : ℝ} (hc : 0 ≤ C) (hs : 8*C*H.stock w 0 ≤ 1)
    (h : ∀ k < N, H.stock w k ≤ 2*H.stock w 0 →
      (∑ i ∈ univ.filter (fun i => H.born i = k+1), w i) ≤
        C * (∑ i ∈ L k, w i) * (∑ j ∈ R k, w j)) :
    ∀ k < N, (∑ i ∈ univ.filter (fun i => H.born i = k+1), w i) ≤
        C * (∑ i ∈ L k, w i) * (∑ j ∈ R k, w j) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    apply h k hk
    have hm : H.stock w k - H.stock w 0 ≤ H.moving w 0 :=
      ((H.restrictEvents k hk.le).prefix_mass w hw hc hs
        (fun n hn => ih n hn (hn.trans hk)) k le_rfl).2.1
    linarith only [hm,(H.moving_le w hw 0).1]

end Glass.MeetingOrder

