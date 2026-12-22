import Next.FrontHistory
import Next.RecordedSlice
import Next.TerminalFlight
import Next.FreshFlight

open Set
namespace Glass.FrontHistory

/-- A terminal front stronger than the freshly generated mass carries
an initial label. Its recorded position is the end of the free flight
from the last event at or before time four. -/
theorem flight_record {α : Type*} [Fintype α] [DecidableEq α]
    {G : FrontHistory} {L R : ℕ → Finset α} (H : MeetingOrder α G.N L R)
    {n : ℕ} (hn : n ≤ G.N) (x v : ℕ → ℕ → ℝ) {X A V C : ℝ}
    (ht : MonotoneOn G.t (Iic n)) (ht₀ : G.t 0 = 0) (ht₄ : G.t n ≤ 4)
    (hx : ∀ i, H.born i = 0 → 0 < H.died i → x 0 (H.pos 0 i) ∈ Icc 0 X)
    (hstep : ∀ k < G.N, ∀ i, H.born i ≤ k → k+1 < H.died i →
      x (k+1) (H.pos (k+1) i) = x k (H.pos k i) + (G.t (k+1)-G.t k)*v k (H.pos k i))
    (hspeed : ∀ k ≤ n, ∀ i, H.born i ≤ k → k < H.died i →
      (H.family i = 0 → v k (H.pos k i) < -(1/2)) ∧
      (H.family i = 2 → 1/2 < v k (H.pos k i)))
    (Y : ℕ → ℝ) (hend : ∀ i, H.born i ≤ n → n < H.died i →
      Y (H.pos n i) = x n (H.pos n i) + (4-G.t n)*v n (H.pos n i))
    (hy : ∀ j : Fin (G.b n).m, Y j.val = slabPos (G.b n) 4 j)
    (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (hc : 0 ≤ C) (hs : 8*C*H.stock w 0 ≤ 1)
    (hcost : ∀ k < G.N, (∑ i ∈ Finset.univ.filter (fun i => H.born i = k+1), w i) ≤
      C * (∑ i ∈ L k, w i) * (∑ j ∈ R k, w j))
    (hc₀ : ∀ j, |((G.b n).f j).left| ≤ ∑ i ∈ H.activeAt n j.val 0, w i)
    (hc₂ : ∀ j, |((G.b n).f j).right| ≤ ∑ i ∈ H.activeAt n j.val 2, w i)
    (hAV : 8*C*H.moving w 0*H.stock w 0 ≤ A*V) :
    RecordedFlight X A V (G.b n) := by
  obtain ⟨hl,hr⟩ := H.terminal_flight hn G.t x v ht ht₀ ht₄ hx hstep hspeed Y hend
  obtain ⟨e,he,hb,h₀,h₂⟩ := H.fresh_flight w hw hc hs hcost hn
    (fun j => Y j.val) (G.b n).f hc₀ hc₂ (a := 0) (b := X)
    (fun j => hl j.val) (fun j => hr j.val)
  refine ⟨e,he,hb.trans hAV,?_,?_⟩
  · intro j
    rw [← hy j]
    exact h₀ j
  · intro j
    rw [← hy j]
    exact h₂ j

end Glass.FrontHistory
