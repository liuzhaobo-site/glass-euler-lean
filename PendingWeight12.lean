import MixedGrid12
import Evolution12

/-! Approaching-wave weights on actual labels. All unborn labels are
reserved in full. A label can enter the active sum only by spending its
own reservation, so the weight never increases at an interaction. -/
noncomputable section
open Set
namespace Glass.Evolution12.Run
open New12 MixedGrid12

structure Rule where
  eval : Fin 4 → Option Bool → Bool → ℝ
  bounds : ∀ i s b, eval i s b ∈ Icc (0:ℝ) 1

variable {G : FrontHistory} {ι : Type} [Fintype ι] [DecidableEq ι]
  {γ X δ C S : ℝ} {K : Set (ℝ × ℝ × ℝ)} {m k : ℕ}
  (r : Run G ι γ X δ C S K m)

def share (k j : ℕ) (p : Rule) (i : ι) :=
  if r.tr.birth i ≤ k then
    if k < r.tr.death i then p.eval (r.tr.family i) (r.tag i) (decide (r.tr.order.pos k i < j))
    else 0
  else 1

def reserve (k j : ℕ) (p : Rule) := ∑ i, r.w i * r.share k j p i

theorem share_bounds (k j : ℕ) (p : Rule) (i : ι) :
    r.share k j p i ∈ Icc (0:ℝ) 1 := by
  unfold share
  split
  · split
    · exact p.bounds _ _ _
    exact ⟨le_rfl,zero_le_one⟩
  exact ⟨zero_le_one,le_rfl⟩

theorem reserve_bounds (k j : ℕ) (p : Rule) : r.reserve k j p ∈ Icc 0 r.total := by
  obtain ⟨hw,_⟩ := r.tr.order.cutoff_mass r.w r.gen r.nonneg r.coeff r.small
    r.born r.zero r.cost r.growth
  exact ⟨Finset.sum_nonneg fun i _ => mul_nonneg (r.nonneg _) (r.share_bounds k j p i).1,
    (Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (r.nonneg i)
      (r.share_bounds k j p i).2).trans hw⟩

private theorem position_test {a : SlabData} {j : ℕ} {z t : ℝ} (hj : j < a.m)
    (ho : Monotone (slabPos a t)) :
    j < rank (slabPos a t) z ↔ slabPos a t ⟨j,hj⟩ ≤ z := by
  exact Fin.lt_card_filter_univ_iff_apply_of_imp (j := (⟨j,hj⟩ : Fin a.m))
    (fun i => slabPos a t i ≤ z) (fun _ _ h h' => (ho h).trans h')

theorem reserve_event (hk : k < G.N) (z : ℝ) (p : Rule) :
    r.reserve (k+1) (rank (slabPos (G.b (k+1)) (G.t (k+1))) z) p ≤
    r.reserve k (rank (slabPos (G.b k) (G.t (k+1))) z) p := by
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (r.nonneg i)
  by_cases hb : r.tr.birth i ≤ k
  · by_cases hd : k+1 < r.tr.death i
    · have hd' : k < r.tr.death i := by omega
      have hb' : r.tr.birth i ≤ k+1 := by omega
      have hi := r.valid k hk.le i hb hd'
      have hi' := r.valid (k+1) hk i hb' hd
      have he := r.follow hk i hb hd
      simp only [FrontHistory.position,dite_eq_left hi,dite_eq_left hi'] at he
      simp only [share,hb,hb',hd,hd',ite_true]
      have hiff : r.tr.order.pos (k+1) i < rank (slabPos (G.b (k+1)) (G.t (k+1))) z ↔
          r.tr.order.pos k i < rank (slabPos (G.b k) (G.t (k+1))) z := by
        rw [position_test hi' (r.faces (k+1) hk).1,position_test hi (r.faces k hk.le).2,he]
      rw [decide_eq_decide.mpr hiff]
    rw [show r.share (k+1) (rank (slabPos (G.b (k+1)) (G.t (k+1))) z) p i = 0 by
      simp [share,hb.trans (Nat.le_succ _),hd]]
    exact (r.share_bounds _ _ _ _).1
  rw [show r.share k (rank (slabPos (G.b k) (G.t (k+1))) z) p i = 1 by simp [share,hb]]
  exact (r.share_bounds _ _ _ _).2

/-- Moving one index in a *fixed* row changes exactly the mass at
that index. The label identity is used even for a merged front. -/
theorem reserve_jump (hk : k ≤ G.N) (j : Fin (G.b k).m) (p : Rule) :
    r.reserve k (j.val+1) p - r.reserve k j.val p =
    size ((G.b k).f j) * (p.eval (family ((G.b k).f j)) (shock ((G.b k).f j)) true -
      p.eval (family ((G.b k).f j)) (shock ((G.b k).f j)) false) := by
  let q := fun b => p.eval (family ((G.b k).f j)) (shock ((G.b k).f j)) b
  have he : size ((G.b k).f j) = ∑ i ∈ r.occ k j.val, r.w i := r.exactSize k hk j
  rw [reserve,reserve,← Finset.sum_sub_distrib,he,Finset.sum_mul]
  change _ = ∑ i ∈ r.occ k j.val, r.w i * (q true-q false)
  rw [show r.occ k j.val = Finset.univ.filter (fun i =>
      r.tr.birth i ≤ k ∧ k < r.tr.death i ∧ r.tr.order.pos k i = j.val) by rfl,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_sub]
  by_cases hb : r.tr.birth i ≤ k
  · by_cases hd : k < r.tr.death i
    · by_cases hx : r.tr.order.pos k i = j.val
      · obtain ⟨hf,hs⟩ := r.aligned k hk j i hb hd hx
        simp [share,hb,hd,hx,hf,hs,q]
      have hh : r.tr.order.pos k i < j.val+1 ↔ r.tr.order.pos k i < j.val := by omega
      simp only [share,hb,hd,ite_true,decide_eq_decide.mpr hh,hx]
      simp
    simp [share,hb,hd]
  simp [share,hb]

theorem reserve_change (k j : ℕ) (p q : Rule) :
    |r.reserve k j p - r.reserve k j q| ≤ r.total := by
  have hp := r.reserve_bounds k j p
  have hq := r.reserve_bounds k j q
  exact abs_le.mpr ⟨by linarith [hp.1,hq.2],by linarith [hp.2,hq.1]⟩

end Glass.Evolution12.Run
