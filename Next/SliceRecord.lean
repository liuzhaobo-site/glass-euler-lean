import Next.FrontHistory
import Next.RecordedSlice
import Next.ActiveBudgets

open Set
namespace Glass.FrontHistory

/-- Read a time slice on a closed flight interval. Both strength bounds
are obtained from the active labels of that same flight. -/
theorem slice_record {G : FrontHistory} {γ δ M B S X A V t : ℝ}
    {K : Set (ℝ × ℝ × ℝ)} {p : State} {F : Path} {n : ℕ}
    {α : Type*} [Fintype α] [DecidableEq α] {L R : ℕ → Finset α}
    (h : G.Evolves γ δ M B S K p F) (hn : n ≤ G.N)
    (ht : t ∈ Icc (G.t n) (G.t (n+1)))
    (H : MeetingOrder α G.N L R) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    {C : ℝ} (hc : 0 ≤ C) (hs : 8*C*H.stock w 0 ≤ 1)
    (hcost : ∀ k < G.N, (∑ i ∈ Finset.univ.filter (fun i => H.born i = k+1), w i) ≤
      C * (∑ i ∈ L k, w i) * (∑ j ∈ R k, w j))
    (hc₀ : ∀ j, |((G.b n).f j).left| ≤ ∑ i ∈ H.activeAt n j.val 0, w i)
    (hc₂ : ∀ j, |((G.b n).f j).right| ≤ ∑ i ∈ H.activeAt n j.val 2, w i)
    (hc₃ : ∀ j, ((G.b n).f j).extra ≤ ∑ i ∈ H.activeAt n j.val 3, w i)
    (hz : ∀ i, H.family i = 3 → 0 < H.born i)
    (hsmall : ∀ i, ((G.b n).f i).Small γ V)
    (hA : 4*H.moving w 0 ≤ A) (hV : 8*C*H.moving w 0*H.stock w 0 ≤ A*V) :
    RecordedSlice γ X A V t p (F t) (G.b n) := by
  obtain ⟨hm,hf,_,_,hp,htail,_⟩ := h.2.2.2.2 n hn
  obtain ⟨ho,he⟩ := hm t ht
  obtain ⟨ha,hb⟩ := H.active_budgets w hw hc hs hcost hn (G.b n).f hc₀ hc₂ hc₃ hz
  refine ⟨ho,?_,hp,htail,⟨δ,S,K,hf⟩,hsmall,ha.trans hA,hb.trans hV⟩
  rw [he]
  exact Filter.EventuallyEq.rfl

end Glass.FrontHistory
