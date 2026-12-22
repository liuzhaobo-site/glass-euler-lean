import Next.FlightRecord
import Next.SliceRecord
import Next.ShockLabels
import Next.RecordedTracking

open Set MeasureTheory
namespace Glass.FrontHistory

noncomputable def position (G : FrontHistory) (k : ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  if hi : i < (G.b k).m then slabPos (G.b k) t ⟨i,hi⟩ else 0

noncomputable def velocity (G : FrontHistory) (k : ℕ) (i : ℕ) : ℝ :=
  if hi : i < (G.b k).m then (G.b k).s ⟨i,hi⟩ else 0

theorem position_eq (G : FrontHistory) (k : ℕ) (r s : ℝ) (i : ℕ) :
    G.position k r i = G.position k s i + (r-s)*G.velocity k i := by
  unfold position velocity
  split
  · unfold slabPos
    ring
  · simp

variable {α : Type} [Fintype α] [DecidableEq α] {L R : ℕ → Finset α}

structure LabelHistory (G : FrontHistory) (H : MeetingOrder α G.N L R) (w : α → ℝ)
    (γ X C A V : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  coeff : 0 ≤ C
  small : 8*C*H.stock w 0 ≤ 1
  acoustic : 4*H.moving w 0 ≤ A
  fresh : 8*C*H.moving w 0*H.stock w 0 ≤ A*V
  localCost : ∀ k < G.N, (∑ i ∈ Finset.univ.filter (fun i => H.born i = k+1), w i) ≤
    C * (∑ i ∈ L k, w i) * (∑ j ∈ R k, w j)
  left : ∀ k ≤ G.N, ∀ j, |((G.b k).f j).left| ≤ ∑ i ∈ H.activeAt k j.val 0, w i
  right : ∀ k ≤ G.N, ∀ j, |((G.b k).f j).right| ≤ ∑ i ∈ H.activeAt k j.val 2, w i
  extra : ∀ k ≤ G.N, ∀ j, ((G.b k).f j).extra ≤ ∑ i ∈ H.activeAt k j.val 3, w i
  initial : ∀ i, H.family i = 3 → 0 < H.born i
  states : ∀ k ≤ G.N, ∀ i, ((G.b k).f i).Small γ V
  start : ∀ i, H.born i = 0 → 0 < H.died i → G.position 0 (G.t 0) (H.pos 0 i) ∈ Icc 0 X
  join : ∀ k < G.N, ∀ i, H.born i ≤ k → k+1 < H.died i →
    G.position (k+1) (G.t (k+1)) (H.pos (k+1) i) = G.position k (G.t (k+1)) (H.pos k i)
  speeds : ∀ k ≤ G.N, ∀ i, H.born i ≤ k → k < H.died i →
    (H.family i = 0 → G.velocity k (H.pos k i) < -(1/2)) ∧
    (H.family i = 2 → 1/2 < G.velocity k (H.pos k i))
  shocks : ∃ E, G.ShockLabels H w E

variable {γ X C A V δ M B S : ℝ} {K : Set (ℝ × ℝ × ℝ)} {p : State} {F : Path}
    {G : FrontHistory} {H : MeetingOrder α G.N L R} {w : α → ℝ}

theorem LabelHistory.record (h : G.LabelHistory H w γ X C A V)
    (hg : 1 < γ) (hX : 0 < X) (hf : G.Evolves γ δ M B S K p F) :
    RecordedTrial γ X A V (S/X) B p F := by
  classical
  choose n hn hn' using fun t : Icc (0:ℝ) 8 => hf.cover t.val t.property
  let k := fun t : ℝ => if ht : t ∈ Icc (0:ℝ) 8 then n ⟨t,ht⟩ else 0
  have ok (t : ℝ) (ht : t ∈ Icc (0:ℝ) 8) :
      k t ≤ G.N ∧ t ∈ Icc (G.t (k t)) (G.t (k t+1)) := by
    simp only [k,dite_eq_left ht]
    exact ⟨hn _, hn' ⟨t,ht⟩⟩
  refine ⟨fun t => G.b (k t),?_,?_,?_⟩
  · intro t ht
    obtain ⟨hk,hk'⟩ := ok t ht
    exact slice_record hf hk hk' H w h.nonneg h.coeff h.small h.localCost
      (h.left _ hk) (h.right _ hk) (h.extra _ hk) h.initial (h.states _ hk) h.acoustic h.fresh
  · obtain ⟨hk,hk'⟩ := ok 4 (by norm_num)
    refine flight_record H hk (fun j => G.position j (G.t j)) G.velocity
      (hf.2.1.mono (Iic_subset_Iic.mpr (Nat.le_succ_of_le hk))) hf.2.2.1 hk'.1 h.start ?_
      (fun j hj => h.speeds j (hj.trans hk)) (G.position (k 4) 4) ?_ ?_
      w h.nonneg h.coeff h.small h.localCost (h.left _ hk) (h.right _ hk) h.fresh
    · intro j hj i hi hd
      exact (h.join j hj i hi hd).trans (G.position_eq _ _ _ _)
    · intro i _ _
      exact G.position_eq _ _ _ _
    · intro j
      simp [position,j.isLt]
  intro u hu
  obtain ⟨E,he⟩ := h.shocks
  have hm : H.moving w G.N ≤ A := by
    have hp := (H.prefix_mass w h.nonneg h.coeff h.small h.localCost G.N le_rfl).2.1
    have hn₀ : 0 ≤ H.moving w 0 := Finset.sum_nonneg fun i _ => h.nonneg i
    linarith only [h.acoustic,hp,(H.moving_le w h.nonneg G.N).2,hn₀]
  exact he.stopped_gain h.nonneg hg hX hf hm hu

end Glass.FrontHistory
