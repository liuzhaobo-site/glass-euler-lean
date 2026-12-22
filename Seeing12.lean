import Velo12
import Coupled12
import StateIndex12
import Visible12
open Real Set Filter MeasureTheory
noncomputable section
namespace Glass.TrainMesh12.Passage
open New12 Initial12 Interaction12 Evolution12 StartRow12 Walk12 Walk12.Chain
variable {γ δ ε D C B L V η r c b : ℝ} {K : Set Point} {n m : ℕ}
  {d : TrainData n c b} {F : Path} {Y : ℝ → ℝ}
  (h : Passage d K γ δ ε C L V η r m F Y)

theorem slab (t : ℝ) (ht : t ∈ Icc (0:ℝ) 2) :
    ∃ k ≤ h.x.n, t ∈ Icc (h.x.t k) (h.x.t (k+1)) ∧
      Monotone (slabPos (h.x.b k) t) ∧ F t = slabProfile γ (h.x.b k) t := by
  obtain ⟨M,A,he⟩ := h.evolves
  obtain ⟨k,hk,hu⟩ := he.cover t ⟨ht.1,ht.2.trans (by norm_num)⟩
  exact ⟨k,hk,hu,(he.2.2.2.2 k hk).1 t hu⟩

theorem small : 8*C*mass (h.x.b 0) ≤ 1 := by
  rw [← h.p.walk.initial,h.p.stock]
  exact h.p.small

theorem ahead (H : Box γ D ε K) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 2)
    (y : ℝ) (hy : Y t ≤ y) :
    |log (pressure γ (F t y))| ≤ frontCost D C (h.x.b 0) h.q.main.val ∧
    |F t y 1| ≤ frontCost D C (h.x.b 0) h.q.main.val := by
  obtain ⟨k,hk,hu,hm,he⟩ := h.slab t ht
  have ht' := hu.1.trans ht.2
  obtain ⟨l,hl,_,_,_,_,hv⟩ := h.motion.rows k hk ht'
  rw [hv t ht hu] at hy
  have hp := h.motion.alive.2 k hk ht'
  have hw := h.p.walk.ahead h.p.selected h.p.coeff.le h.small k hk h.q.main h.q.front.1 hp
  rw [hl] at hw
  obtain ⟨hi,hb⟩ := read_right hm l hy
  let a := h.x.b k
  let j := index a t y
  rw [he,slabProfile,slabState,rowGas,gasState_pressure H.gas,log_exp]
  change |(a.p j).1| ≤ _ ∧ |(a.p j).2.1| ≤ _
  have hD := H.lip.1
  have hn : ‖a.p j-base γ‖ ≤ frontCost D C (h.x.b 0) h.q.main.val := by
    obtain ⟨hs,heq⟩ := (h.p.walk.rows k hk).tails
    by_cases hj : j = a.m
    · rw [hj,show a.p a.m = base γ from heq.trans hs,sub_self,norm_zero]
      exact le_trans (mul_nonneg (by positivity : 0 ≤ D+1)
        (Finset.sum_nonneg fun _ _ => (sizes _).1)) (mul_le_mul_of_nonneg_left hw (by positivity))
    have hu' : j < a.m := lt_of_le_of_ne hb hj
    let i : Fin a.m := ⟨j-1,by omega⟩
    have hi' : i.val+1 = j := Nat.sub_add_cancel (show 1 ≤ j from Nat.le_trans
      (Nat.succ_le_succ (Nat.zero_le l.val)) hi)
    have hsub : (∑ v : Fin a.m with i.val < v.val, size (a.f v)) ≤
        ∑ v : Fin a.m with l.val < v.val, size (a.f v) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro v hv
        obtain ⟨hv',hh⟩ := Finset.mem_filter.mp hv
        have hx : l.val+1 ≤ j := hi
        exact Finset.mem_filter.mpr ⟨hv',(show l.val ≤ i.val by omega).trans_lt hh⟩
      exact fun v _ _ => (sizes _).1
    rw [← hi']
    exact (tail_norm H (h.p.walk.rows k hk).legal (heq.trans hs) i).trans
      (mul_le_mul_of_nonneg_left (hsub.trans hw) (by positivity))
  constructor
  · simpa [base] using (norm_fst_le (a.p j-base γ)).trans hn
  simpa [base] using (norm_fst_le (a.p j-base γ).2).trans ((norm_snd_le _).trans hn)

theorem rear (H : Box γ D ε K) (hη : η ≤ 1/2)
    (hb : b ∈ Icc (0:ℝ) (1/8)) (hr : r ≤ 1/16)
    (hu : rearCost C (h.x.b 0) h.q.main.val ≤ r)
    (hcub : 2*shockCoeff γ*(b+2*r)^3 ≤ 2*r)
    (hsm : (D+4)*r ≤ 1/16) (hrb : r ≤ b/8)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 2) (y : ℝ) (hy : y < Y t) (hz : Y t-y ≤ 3/8) :
    let q := log (pressure γ (F t y))
    let S := entropy γ (F t y)
    |q - b| ≤ (D+4)*r ∧ |S - entropy γ (reference γ)| ≤ (D+4)*r ∧
    |acousticC γ q S - chi γ (2*b)| ≤ 4*((D+4)*r) + b^2 ∧
    |F t y 1-b| ≤ (D+4)*r + velC γ*b^2 := by
  obtain ⟨k,hk,hw,hm,he⟩ := h.slab t ht
  have ht' := hw.1.trans ht.2
  obtain ⟨l,hl,ho,hsize,ha,_,hv⟩ := h.motion.rows k hk ht'
  rw [hv t ht hw] at hy hz
  obtain ⟨i,hi,hi',hy'⟩ := read_left hm l hy
  have hp := h.motion.alive.2 k hk ht'
  have hq := h.p.walk.behind_speed h.p.selected H h.p.coeff.le h.small h.q.main
    h.q.front_label (h.q.start hη) k hk t hw ht.2 hp l hl i hi'
    (by linarith only [hz,hy']) hb hr ho hsize ha hu hcub hsm
  have hx : F t y = rowGas γ ((h.x.b k).p i.val) := by
    rw [he]
    exact congrArg (slabState γ (h.x.b k)) hi
  simp only [hx,rowGas,gasState_pressure H.gas,log_exp,gasState_entropy H.gas]
  refine ⟨hq.1,hq.2.1,hq.2.2,?_⟩
  have hD := H.lip.1
  have hd := (h.p.walk.behind h.p.selected H h.p.coeff.le h.small h.q.main
    h.q.front_label (h.q.start hη) k hk t hw ht.2 hp l hl i hi'
    (by linarith only [hz,hy'])).trans (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ D+1))
  let a := h.x.b k
  have hs : size (a.f l) ≤ b+2*r := by linarith only [(abs_le.mp hsize).2]
  have hc := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sizes _).1 hs 3)
    (mul_nonneg zero_le_two (shockCoeff_pos H.gas).le)).trans hcub
  have hh : |(a.p l.val).2.1-b| ≤ 3*r+velC γ*b^2 := by
    rw [velC,dite_eq_left H.gas]
    exact (Classical.choose_spec (velocity_jump H.gas)).2 (h.p.walk.rows k hk).legal l ho
      hb.1 hb.2 ((norm_nonneg _).trans ha) hrb hsize hc ha
  have he' : |(a.p i.val).2.1 - (a.p l.val).2.1| ≤ (D+1)*r :=
    (norm_fst_le (a.p i.val-a.p l.val).2).trans ((norm_snd_le _).trans hd)
  exact (abs_sub_le (a.p i.val).2.1 (a.p l.val).2.1 b).trans ((add_le_add he' hh).trans_eq (by ring))
end Glass.TrainMesh12.Passage
