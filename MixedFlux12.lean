import MixedLocal12

/-! Exact cancellation of the connector flux along both rows, including
coincident positions. Each mixed term is assigned to just one row. -/
noncomputable section
open Set Real
namespace Glass.MixedGrid12
variable {a b : SlabData} {t r : ℝ}

theorem flux_telescope (hr : t < r) (hat : Monotone (slabPos a t)) (har : Monotone (slabPos a r))
    (hbt : Monotone (slabPos b t)) (hbr : Monotone (slabPos b r)) (v : ℕ → ℕ → ℝ) :
    (∑ i : Fin a.m, dx v i.val (seenX a b t i)) +
      (∑ j : Fin b.m, dy v (seenY a b t j) j.val) = v a.m b.m - v 0 0 := by
  let P := fun (i : Fin a.m) (j : Fin b.m) => if before a b t i j then mixed v i.val j.val else 0
  let Q := fun (i : Fin a.m) (j : Fin b.m) => if ¬before a b t i j then mixed v i.val j.val else 0
  have hp (i : Fin a.m) : (∑ j, P i j) =
      dx v i.val (seenX a b t i) - dx v i.val 0 :=
    initial_sum (before a b t i) (before_down hr hbt hbr i) (dx v i.val)
  have hq (j : Fin b.m) : (∑ i, Q i j) =
      dy v (seenY a b t j) j.val - dy v 0 j.val := by
    refine Eq.trans ?_ (initial_sum (fun i => ¬before a b t i j)
      (before_up hr hat har j) (fun i => dy v i j.val))
    apply Finset.sum_congr rfl
    intro i _
    unfold Q
    split
    · unfold mixed dx dy; ring
    rfl
  have h₁ : (∑ i : Fin a.m, ∑ j, P i j) + (∑ j : Fin b.m, ∑ i, Q i j) =
      (∑ i : Fin a.m, (dx v i.val b.m - dx v i.val 0)) := by
    rw [Finset.sum_comm (f := fun j i => Q i j),← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    refine Eq.trans ?_ (tail_total b.m (dx v i.val))
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : before a b t i j <;> simp [P,Q,h,mixed]
  have h₂ (j : ℕ) : ∑ i : Fin a.m, dx v i.val j = v a.m j-v 0 j :=
    tail_total a.m (fun i => v i j)
  have h₃ : ∑ j : Fin b.m, dy v 0 j.val = v 0 b.m-v 0 0 := tail_total b.m (v 0)
  simp only [hp,hq,Finset.sum_sub_distrib,h₂,h₃] at h₁
  linarith only [h₁]

def residual (v F : ℕ → ℕ → ℝ) (s : ℝ) (i j : ℕ) := F i j - s*v i j

theorem local_balance (hr : t < r) (hat : Monotone (slabPos a t)) (har : Monotone (slabPos a r))
    (hbt : Monotone (slabPos b t)) (hbr : Monotone (slabPos b r))
    (v F : ℕ → ℕ → ℝ) (he : F a.m b.m = F 0 0) :
    localRate a b v t =
      (∑ i : Fin a.m, dx (residual v F (a.s i)) i.val (seenX a b t i)) +
      (∑ j : Fin b.m, dy (residual v F (b.s j)) (seenY a b t j) j.val) := by
  have h₁ (i : Fin a.m) (j : ℕ) :
      dx (residual v F (a.s i)) i.val j = dx F i.val j +
        a.s i * (v i.val j-v (i.val+1) j) := by unfold dx residual; ring
  have h₂ (i : ℕ) (j : Fin b.m) :
      dy (residual v F (b.s j)) i j.val = dy F i j.val +
        b.s j * (v i j.val-v i (j.val+1)) := by unfold dy residual; ring
  have h := flux_telescope hr hat har hbt hbr F
  rw [he,sub_self] at h
  simp only [localRate,h₁,h₂,Finset.sum_add_distrib]
  linarith only [h]

end Glass.MixedGrid12
