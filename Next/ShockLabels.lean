import Next.StoppedHistory
import Next.CarrierGain

open Set MeasureTheory
namespace Glass.FrontHistory

variable {α : Type} {L R : ℕ → Finset α} {G : FrontHistory}

noncomputable def directedShock (f : SliceFront) (d : Bool) : ℝ :=
  let r := match f with
    | .wave _ k _ => decide (k = 2)
    | .auxiliary _ => true
  if r = d then f.shockMass else 0

/-- Inheritance is checked locally at a single event in the original
unscaled coordinates. No stopped graph or function of successors is input. -/
def ShockLabels (G : FrontHistory) (H : MeetingOrder α G.N L R) (w : α → ℝ)
    (E : Bool → ∀ k, Fin (G.b k).m → Finset α) : Prop :=
  (∀ d k, k ≤ G.N → ∀ i, directedShock ((G.b k).f i) d = ∑ a ∈ E d k i, w a) ∧
  (∀ d k, k ≤ G.N → ∀ i, ∀ a ∈ E d k i,
    H.born a ≤ k ∧ k < H.died a ∧ H.pos k a = i.val ∧ H.family a = (if d then 2 else 0)) ∧
  ∀ d k, k < G.N → ∀ i, ∀ a ∈ E d (k+1) i, H.born a ≠ k+1 →
    ∃ j, slabPos (G.b k) (G.t (k+1)) j = slabPos (G.b (k+1)) (G.t (k+1)) i ∧ a ∈ E d k j

variable {γ δ M B S X A : ℝ} {K : Set (ℝ × ℝ × ℝ)} {p : State} {F : Path}
    {H : MeetingOrder α G.N L R} {w : α → ℝ}
    {E : Bool → ∀ k, Fin (G.b k).m → Finset α}

theorem ShockLabels.stopped_gain [Fintype α] [DecidableEq α]
    (h : G.ShockLabels H w E) (hw : ∀ a, 0 ≤ w a)
    (hg : 1 < γ) (hX : 0 < X) (hf : G.Evolves γ δ M B S K p F) (hm : H.moving w G.N ≤ A)
    {u : ℝ} (hu : u ∈ Icc 0 8) :
    RecordedGain γ X A 8 (S/X) B (F 0) (F u) := by
  obtain ⟨n,hn,ht⟩ := hf.cover u hu
  let P := G.stopped γ X p F n u
  let D := fun d (i : P.Edge) => E d i.1.val i.2
  have hi (i : P.Edge) : i.1.val ≤ G.N := (Nat.le_of_lt_succ i.1.isLt).trans hn
  refine carrier_gain (H := H) (P := P) (E := D) w hw ?_ ?_ hm (hf.valid hg hX hn ht hu)
    (hf.change ht hu)
  · refine ⟨Nat.succ_le_succ hn, fun d i => h.2.1 d _ (hi i) i.2,?_⟩
    intro d i a ha hb
    rcases i with ⟨⟨k,hk⟩,i⟩
    change k < n+1 at hk
    change a ∈ E d k i at ha
    change H.born a ≠ k at hb
    cases k with
    | zero =>
      exact (hb (Nat.eq_zero_of_le_zero (h.2.1 d _ (Nat.zero_le _) i a ha).1)).elim
    | succ k =>
      obtain ⟨j,hj,ha'⟩ := h.2.2 d k (by omega) i a ha hb
      refine ⟨⟨⟨k,show k < n+1 by omega⟩,j⟩,rfl,?_,ha'⟩
      have hc : G.t (k+1) ≤ u := le_trans (hf.2.1
        (show k+1 ∈ Iic (G.N+1) from Nat.le_trans (Nat.le_of_lt hk) (Nat.succ_le_succ hn))
        (show n ∈ Iic (G.N+1) by change n ≤ _; omega) (Nat.le_of_lt_succ hk)) ht.1
      simp only [EntropyRows.endX,EntropyRows.startX,P,stopped,min_eq_left hc,hj]
  · exact fun d i => h.1 d _ (hi i) i.2

end Glass.FrontHistory
