import Flight12
import Next.TrackedPassive
open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass.New12

def RecordedFlight (L A V : ℝ) (b : SlabData) : Prop :=
  ∃ e : Fin b.m → ℝ, (∀ i, 0 ≤ e i) ∧ (∑ i, e i) ≤ A*V ∧
    (∀ i, e i < |(b.f i).left| → Flight L (slabPos b 6 i) false) ∧
    (∀ i, e i < |(b.f i).right| → Flight L (slabPos b 6 i) true)


def RecordedTrial (γ L A V W B : ℝ) (p : State) (F : Path) : Prop :=
  ∃ b : ℝ → SlabData, (∀ t ∈ Icc (0:ℝ) 8, RecordedSlice γ L A V t p (F t) (b t)) ∧
    RecordedFlight L A V (b 6) ∧
    ∀ t ∈ Icc (0:ℝ) 8, RecordedGain γ L A 8 W B (F 0) (F t)

theorem recorded_tracking {γ L A V W ρ : ℝ} {p : State} {F : ℕ → Path} {U : Path}
    {B : ℕ → ℝ} (hg : 1 < γ) (hL : 0 < L) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {a | Physical γ a}) (hw : 0 ≤ W)
    (hb : ∀ n, 0 ≤ B n) (hB : Tendsto B atTop (𝓝 0))
    (hu : ∀ t ∈ Icc 0 8, Near L p ρ (U t))
    (hf : ∀ n, ∀ t ∈ Icc 0 8, Near L p ρ (F n t))
    (hc : ∀ t ∈ Icc 0 8, Tendsto (fun n => l1 L (F n t) (U t)) atTop (𝓝 0))
    (h : ∀ n, RecordedTrial γ L A V W (B n) p (F n)) :
    IntervalTracking γ L A V U p := by
  unfold RecordedTrial at h
  choose b hs hd he using h
  unfold RecordedFlight at hd
  choose fresh hp hsum hl hr' using hd
  refine ⟨W,fun t n => (b n t).m,fun t n => slabPos (b n t) t,fun t n => (b n t).f,
    fresh,?_,fun n => ⟨hp n,hsum n,hl n,hr' n⟩,?_,hw,?_⟩
  · intro t ht n
    have ha := hs n t ht
    exact ⟨ha.2.2.2.2.2.1,(recorded_sound hg hL ha).1,ha.2.2.2.2.2.2⟩
  · intro t ht
    obtain ⟨hi,hlim⟩ := window_convergence hg hL hr hk (hu t ht)
      (fun n => hf n t ht) (hc t ht)
    refine ⟨hi,hlim.congr (fun n => ?_)⟩
    apply integral_congr_ae
    filter_upwards [(recorded_sound hg hL (hs n t ht)).2] with y hy
    rw [hy]
    rfl
  intro t ht
  have hz : (0:ℝ) ∈ Icc 0 8 := by simp
  exact recorded_gain_limit hg hL hr hk (hu _ hz) (hu t ht)
    (fun n => hf n _ hz) (fun n => hf n t ht) (hc _ hz) (hc t ht)
    hb hB (fun n => he n t ht)


theorem recorded_compact {γ : ℝ} {K : Set (ℝ × ℝ × ℝ)} (hg : 1 < γ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L A V W H M S : ℝ} {p : State} {F : ℕ → Path}
      {δ B : ℕ → ℝ} {f : Profile},
      0 < L → 0 < H → 0 ≤ S → 0 ≤ W → closedBall p (2*(C*H)) ⊆ {u | Physical γ u} →
      Tendsto δ atTop (𝓝 0) → Tendsto B atTop (𝓝 0) →
      (∀ n, 0 ≤ B n) → (∀ n, M + B n ≤ H) →
      (∀ n, AnchoredTrial γ L 8 (δ n) M (B n) S K p (F n)) →
      (∀ n, RecordedTrial γ L A V W (B n) p (F n)) →
      Integrable f (dx L) → Tendsto (fun n => l1 L (F n 0) f) atTop (𝓝 0) →
      ∃ U : Path, Budget L 8 p (2*(C*H)) U ∧ LipBound L 8 (C*H*S) U ∧
        Admissible γ L 8 U ∧ SliceEq L (U 0) f ∧ IntervalTracking γ L A V U p := by
  obtain ⟨D,hD,hd⟩ := anchored_compact hg hK
  obtain ⟨E,hE,he⟩ := anchored_estimates hg hK
  let C := max D E
  have hC : 0 < C := hD.trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro L A V W H M S p F δ B f hL hH hS hW hk hδ hB hb hm ha hr hi hinit
  have h₈ : (0:ℝ) < 8 := by norm_num
  have hD' := mul_le_mul_of_nonneg_right (show D ≤ C from le_max_left _ _) hH.le
  have hE' := mul_le_mul_of_nonneg_right (show E ≤ C from le_max_right _ _) hH.le
  have hD₂ := mul_le_mul_of_nonneg_left hD' (show (0:ℝ) ≤ 2 by norm_num)
  have hE₂ := mul_le_mul_of_nonneg_left hE' (show (0:ℝ) ≤ 2 by norm_num)
  obtain ⟨U,k,hk',hu,hl,had,h₀,ht⟩ := hd hL h₈ hH hS
    ((closedBall_subset_closedBall hD₂).trans hk) hδ hB hm ha
  have hu' := budget_mono hu hD₂
  refine ⟨U,hu',?_,had,h₀ _ hi hinit,?_⟩
  · intro s hs t ht'
    exact (hl s hs t ht').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hD' hS) (abs_nonneg _))
  refine recorded_tracking (F := F ∘ k) (B := B ∘ k) hg hL (by positivity) hk hW
    (fun n => hb (k n)) (hB.comp hk'.tendsto_atTop) hu'.2
    (fun n => (budget_mono (he h₈ hS (hm (k n)) (ha (k n))).1 hE₂).2)
    ?_ (fun n => hr (k n))
  intro t ht'
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht ε hε] with n hx
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (l1_nonneg _ _ _)]
  exact hx t ht'

end Glass.New12
open Glass.New12
namespace Glass.MeetingOrder
open Finset


/-- Include the last free segment. The minimum directed speed is
at least three quarters even if some of the time steps are zero.
The equivalent constant velocity is used only for the exit test. -/
private theorem flight_to_six {b : ℝ} {n : ℕ} (t X v : ℕ → ℝ) (right : Bool)
    (ht : MonotoneOn t (Set.Iic n)) (ht₀ : t 0 = 0) (ht₄ : t n ≤ 6)
    (hx : X 0 ∈ Icc 0 b)
    (he : ∀ k < n, X (k+1) = X k + (t (k+1)-t k)*v k)
    (hv : ∀ k ≤ n, if right then 3/4 ≤ v k else v k ≤ -(3/4))
    (y : ℝ) (hend : y = X n + (6-t n)*v n) :
    Flight b y right := by
  let d : ℝ := if right then 1 else -1
  have hs (k : ℕ) (hk : k ≤ n) : 3/4 ≤ d*v k := by
    have hh := hv k hk
    cases right
    · change v k ≤ -(3/4) at hh
      change 3/4 ≤ (-1)*v k
      linarith only [hh]
    · change 3/4 ≤ 1*v k
      rw [one_mul]
      exact hh
  obtain ⟨j,hj,hmin⟩ := (range (n+1)).exists_min_image (fun k => d*v k)
    ⟨n,mem_range.mpr (Nat.lt_succ_self _)⟩
  have hinc (k : ℕ) (hk : k ∈ range n) :
      (d*v j)*(t (k+1)-t k) ≤ d*(X (k+1)-X k) := by
    have hk' := mem_range.mp hk
    have hn : 0 ≤ t (k+1)-t k := sub_nonneg.mpr (ht
      (Set.mem_Iic.mpr hk'.le) (Set.mem_Iic.mpr hk') (Nat.le_succ k))
    rw [he k hk',add_sub_cancel_left,mul_comm (t (k+1)-t k) (v k),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hmin k (mem_range.mpr (by omega))) hn
  have hsum := sum_le_sum hinc
  rw [← mul_sum,← mul_sum,sum_range_sub,sum_range_sub,ht₀,sub_zero] at hsum
  have hterm := mul_le_mul_of_nonneg_right (hmin n (mem_range.mpr (Nat.lt_succ_self n)))
    (sub_nonneg.mpr ht₄)
  have hd : 9/2 ≤ d*(y-X 0) := by
    calc
      9/2 ≤ (d*v j)*6 := by linarith only [hs j (Nat.lt_succ_iff.mp (mem_range.mp hj))]
      _ = (d*v j)*t n + (d*v j)*(6-t n) := by ring
      _ ≤ d*(X n-X 0) + (d*v n)*(6-t n) := add_le_add hsum hterm
      _ = d*(y-X 0) := by rw [hend]; ring
  refine ⟨1,(fun k => if k = 0 then 0 else 6),(fun k => if k = 0 then X 0 else y),
    (fun _ => (y-X 0)/6),?_,rfl,rfl,hx,rfl,?_,?_⟩
  · intro i _ k hk hik
    have hk' := Set.mem_Iic.mp hk
    have hi : i = 0 := by omega
    have hk₁ : k = 1 := by omega
    rw [hi,hk₁]
    norm_num
  · intro k hk
    have hk₀ : k = 0 := by omega
    rw [hk₀]
    norm_num
    ring
  · intro _ _
    cases right <;> norm_num [d] at hd ⊢ <;> linarith only [hd]

variable {ι : Type*} [Fintype ι] {N : ℕ} {L R : ℕ → Finset ι}

/-- Initial labels alive at the last event reach their terminal
positions without requiring a fictitious event at time six. -/
theorem terminal_flight12 (H : MeetingOrder ι N L R) {n : ℕ} (hn : n ≤ N)
    (t : ℕ → ℝ) (X v : ℕ → ℕ → ℝ) {b : ℝ}
    (ht : MonotoneOn t (Set.Iic n)) (ht₀ : t 0 = 0) (ht₄ : t n ≤ 6)
    (hx : ∀ i, H.born i = 0 → 0 < H.died i → X 0 (H.pos 0 i) ∈ Icc 0 b)
    (hstep : ∀ k < N, ∀ i, H.born i ≤ k → k+1 < H.died i →
      X (k+1) (H.pos (k+1) i) = X k (H.pos k i) + (t (k+1)-t k)*v k (H.pos k i))
    (hspeed : ∀ k ≤ n, ∀ i, H.born i ≤ k → k < H.died i →
      (H.family i = 0 → v k (H.pos k i) ≤ -(3/4)) ∧
      (H.family i = 2 → 3/4 ≤ v k (H.pos k i)))
    (Y : ℕ → ℝ) (hend : ∀ i, H.born i ≤ n → n < H.died i →
      Y (H.pos n i) = X n (H.pos n i) + (6-t n)*v n (H.pos n i)) :
    (∀ j i, i ∈ H.activeAt n j 0 → H.born i = 0 → Flight b (Y j) false) ∧
    (∀ j i, i ∈ H.activeAt n j 2 → H.born i = 0 → Flight b (Y j) true) := by
  have flight (right : Bool) (j : ℕ) (i : ι)
      (hi : i ∈ H.activeAt n j (if right then 2 else 0)) (hb : H.born i = 0) :
      Flight b (Y j) right := by
    obtain ⟨hp,_,hd,hf⟩ := (mem_filter.mp hi).2
    have hborn (k : ℕ) : H.born i ≤ k := hb.le.trans (Nat.zero_le k)
    rw [← hp]
    refine flight_to_six t (fun k => X k (H.pos k i)) (fun k => v k (H.pos k i))
      right ht ht₀ ht₄ (hx i hb ((Nat.zero_le n).trans_lt hd)) ?_ ?_ _ (hend i (hborn n) hd)
    · intro k hk
      exact hstep k (hk.trans_le hn) i (hborn k) ((Nat.succ_le_of_lt hk).trans_lt hd)
    intro k hk
    have hv := hspeed k hk i (hborn k) (hk.trans_lt hd)
    cases right
    · exact hv.1 hf
    · exact hv.2 hf
  exact ⟨flight false,flight true⟩


variable [DecidableEq ι]
theorem fresh_flight12 (H : MeetingOrder ι N L R) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {C : ℝ} (hc : 0 ≤ C) (hs : 8*C*H.stock w 0 ≤ 1)
    (hcost : ∀ k < N, (∑ i ∈ univ.filter (fun i => H.born i = k+1), w i) ≤
      C * (∑ i ∈ L k, w i) * (∑ j ∈ R k, w j))
    {n m : ℕ} (hn : n ≤ N) (x : Fin m → ℝ) (f : Fin m → SliceFront)
    (hc₀ : ∀ j, |(f j).left| ≤ ∑ i ∈ H.activeAt n j.val 0, w i)
    (hc₂ : ∀ j, |(f j).right| ≤ ∑ i ∈ H.activeAt n j.val 2, w i)
    {b : ℝ}
    (hl : ∀ (j : Fin m) i, i ∈ H.activeAt n j.val 0 → H.born i = 0 → Flight b (x j) false)
    (hr : ∀ (j : Fin m) i, i ∈ H.activeAt n j.val 2 → H.born i = 0 → Flight b (x j) true) :
    ∃ fresh : Fin m → ℝ, (∀ j, 0 ≤ fresh j) ∧
      (∑ j, fresh j) ≤ 8*C*H.moving w 0*H.stock w 0 ∧
      (∀ j, fresh j < |(f j).left| → Flight b (x j) false) ∧
      (∀ j, fresh j < |(f j).right| → Flight b (x j) true) := by
  let S := univ.filter (fun i => 0 < H.born i ∧ H.born i ≤ n)
  let fresh := fun j : Fin m => ∑ i ∈ S.filter (fun i => H.pos n i = j.val), w i
  have h (j : Fin m) (k : Fin 4) (hh : fresh j < ∑ i ∈ H.activeAt n j.val k, w i) :
      ∃ i ∈ H.activeAt n j.val k, H.born i = 0 := by
    by_contra! he
    refine hh.not_ge (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hw i))
    intro i hi
    obtain ⟨hp,hb,_,_⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero (he i hi),hb⟩,hp⟩
  refine ⟨fresh,fun _ => sum_nonneg fun i _ => hw i,
    (H.fresh_mass w hw n m).trans (H.prefix_mass w hw hc hs hcost n hn).1,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,hb⟩ := h j 0 (hj.trans_le (hc₀ j))
    exact hl j i hi hb
  · intro j hj
    obtain ⟨i,hi,hb⟩ := h j 2 (hj.trans_le (hc₂ j))
    exact hr j i hi hb

end Glass.MeetingOrder
namespace Glass.FrontHistory


/-- A terminal front stronger than the freshly generated mass carries
an initial label. Its recorded position is the end of the free flight
from the last event at or before time six. -/
theorem flight_record12 {α : Type*} [Fintype α] [DecidableEq α]
    {G : FrontHistory} {L R : ℕ → Finset α} (H : MeetingOrder α G.N L R)
    {n : ℕ} (hn : n ≤ G.N) (x v : ℕ → ℕ → ℝ) {X A V C : ℝ}
    (ht : MonotoneOn G.t (Iic n)) (ht₀ : G.t 0 = 0) (ht₄ : G.t n ≤ 6)
    (hx : ∀ i, H.born i = 0 → 0 < H.died i → x 0 (H.pos 0 i) ∈ Icc 0 X)
    (hstep : ∀ k < G.N, ∀ i, H.born i ≤ k → k+1 < H.died i →
      x (k+1) (H.pos (k+1) i) = x k (H.pos k i) + (G.t (k+1)-G.t k)*v k (H.pos k i))
    (hspeed : ∀ k ≤ n, ∀ i, H.born i ≤ k → k < H.died i →
      (H.family i = 0 → v k (H.pos k i) ≤ -(3/4)) ∧
      (H.family i = 2 → 3/4 ≤ v k (H.pos k i)))
    (Y : ℕ → ℝ) (hend : ∀ i, H.born i ≤ n → n < H.died i →
      Y (H.pos n i) = x n (H.pos n i) + (6-G.t n)*v n (H.pos n i))
    (hy : ∀ j : Fin (G.b n).m, Y j.val = slabPos (G.b n) 6 j)
    (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (hc : 0 ≤ C) (hs : 8*C*H.stock w 0 ≤ 1)
    (hcost : ∀ k < G.N, (∑ i ∈ Finset.univ.filter (fun i => H.born i = k+1), w i) ≤
      C * (∑ i ∈ L k, w i) * (∑ j ∈ R k, w j))
    (hc₀ : ∀ j, |((G.b n).f j).left| ≤ ∑ i ∈ H.activeAt n j.val 0, w i)
    (hc₂ : ∀ j, |((G.b n).f j).right| ≤ ∑ i ∈ H.activeAt n j.val 2, w i)
    (hAV : 8*C*H.moving w 0*H.stock w 0 ≤ A*V) :
    New12.RecordedFlight X A V (G.b n) := by
  obtain ⟨hl,hr⟩ := H.terminal_flight12 hn G.t x v ht ht₀ ht₄ hx hstep hspeed Y hend
  obtain ⟨e,he,hb,h₀,h₂⟩ := H.fresh_flight12 w hw hc hs hcost hn
    (fun j => Y j.val) (G.b n).f hc₀ hc₂ (b := X)
    (fun j => hl j.val) (fun j => hr j.val)
  refine ⟨e,he,hb.trans hAV,?_,?_⟩
  · intro j
    rw [← hy j]
    exact h₀ j
  · intro j
    rw [← hy j]
    exact h₂ j

variable {α : Type} [Fintype α] [DecidableEq α] {L R : ℕ → Finset α}

structure LabelHistory12 (G : FrontHistory) (H : MeetingOrder α G.N L R) (w : α → ℝ)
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
    (H.family i = 0 → G.velocity k (H.pos k i) ≤ -(3/4)) ∧
    (H.family i = 2 → 3/4 ≤ G.velocity k (H.pos k i))
  shocks : ∃ E, G.ShockLabels H w E

variable {γ X C A V δ M B S : ℝ} {K : Set (ℝ × ℝ × ℝ)} {p : State} {F : Path}
    {G : FrontHistory} {H : MeetingOrder α G.N L R} {w : α → ℝ}

theorem LabelHistory12.record (h : G.LabelHistory12 H w γ X C A V)
    (hg : 1 < γ) (hX : 0 < X) (hf : G.Evolves γ δ M B S K p F) :
    New12.RecordedTrial γ X A V (S/X) B p F := by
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
  · obtain ⟨hk,hk'⟩ := ok 6 (by norm_num)
    refine flight_record12 H hk (fun j => G.position j (G.t j)) G.velocity
      (hf.2.1.mono (Iic_subset_Iic.mpr (Nat.le_succ_of_le hk))) hf.2.2.1 hk'.1 h.start ?_
      (fun j hj => h.speeds j (hj.trans hk)) (G.position (k 6) 6) ?_ ?_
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
