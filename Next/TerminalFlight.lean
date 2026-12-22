import Next.WeakFlight
import Mathlib.Data.Finset.Max

open Finset Set
namespace Glass.MeetingOrder

/-- Include the last free segment. The minimum directed speed is
strictly above one half even if some of the time steps are zero.
The equivalent constant velocity is used only for the exit test. -/
private theorem flight_to_four {a b : ℝ} {n : ℕ} (t X v : ℕ → ℝ) (right : Bool)
    (ht : MonotoneOn t (Set.Iic n)) (ht₀ : t 0 = 0) (ht₄ : t n ≤ 4)
    (hx : X 0 ∈ Icc a b)
    (he : ∀ k < n, X (k+1) = X k + (t (k+1)-t k)*v k)
    (hv : ∀ k ≤ n, if right then 1/2 < v k else v k < -(1/2))
    (y : ℝ) (hend : y = X n + (4-t n)*v n) :
    DirectFlight a b y right := by
  let d : ℝ := if right then 1 else -1
  have hs (k : ℕ) (hk : k ≤ n) : 1/2 < d*v k := by
    have hh := hv k hk
    cases right
    · change v k < -(1/2) at hh
      change 1/2 < (-1)*v k
      linarith only [hh]
    · change 1/2 < 1*v k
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
  have hd : 2 < d*(y-X 0) := by
    calc
      2 < (d*v j)*4 := by linarith only [hs j (Nat.lt_succ_iff.mp (mem_range.mp hj))]
      _ = (d*v j)*t n + (d*v j)*(4-t n) := by ring
      _ ≤ d*(X n-X 0) + (d*v n)*(4-t n) := add_le_add hsum hterm
      _ = d*(y-X 0) := by rw [hend]; ring
  refine ⟨1,(fun k => if k = 0 then 0 else 4),(fun k => if k = 0 then X 0 else y),
    (fun _ => (y-X 0)/4),?_,rfl,rfl,hx,rfl,?_,?_⟩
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
positions without requiring a fictitious event at time four. -/
theorem terminal_flight (H : MeetingOrder ι N L R) {n : ℕ} (hn : n ≤ N)
    (t : ℕ → ℝ) (X v : ℕ → ℕ → ℝ) {a b : ℝ}
    (ht : MonotoneOn t (Set.Iic n)) (ht₀ : t 0 = 0) (ht₄ : t n ≤ 4)
    (hx : ∀ i, H.born i = 0 → 0 < H.died i → X 0 (H.pos 0 i) ∈ Icc a b)
    (hstep : ∀ k < N, ∀ i, H.born i ≤ k → k+1 < H.died i →
      X (k+1) (H.pos (k+1) i) = X k (H.pos k i) + (t (k+1)-t k)*v k (H.pos k i))
    (hspeed : ∀ k ≤ n, ∀ i, H.born i ≤ k → k < H.died i →
      (H.family i = 0 → v k (H.pos k i) < -(1/2)) ∧
      (H.family i = 2 → 1/2 < v k (H.pos k i)))
    (Y : ℕ → ℝ) (hend : ∀ i, H.born i ≤ n → n < H.died i →
      Y (H.pos n i) = X n (H.pos n i) + (4-t n)*v n (H.pos n i)) :
    (∀ j i, i ∈ H.activeAt n j 0 → H.born i = 0 → DirectFlight a b (Y j) false) ∧
    (∀ j i, i ∈ H.activeAt n j 2 → H.born i = 0 → DirectFlight a b (Y j) true) := by
  have flight (right : Bool) (j : ℕ) (i : ι)
      (hi : i ∈ H.activeAt n j (if right then 2 else 0)) (hb : H.born i = 0) :
      DirectFlight a b (Y j) right := by
    obtain ⟨hp,_,hd,hf⟩ := (mem_filter.mp hi).2
    have hborn (k : ℕ) : H.born i ≤ k := hb.le.trans (Nat.zero_le k)
    rw [← hp]
    refine flight_to_four t (fun k => X k (H.pos k i)) (fun k => v k (H.pos k i))
      right ht ht₀ ht₄ (hx i hb ((Nat.zero_le n).trans_lt hd)) ?_ ?_ _ (hend i (hborn n) hd)
    · intro k hk
      exact hstep k (hk.trans_le hn) i (hborn k) ((Nat.succ_le_of_lt hk).trans_lt hd)
    intro k hk
    have hv := hspeed k hk i (hborn k) (hk.trans_lt hd)
    cases right
    · exact hv.1 hf
    · exact hv.2 hf
  exact ⟨flight false,flight true⟩

end Glass.MeetingOrder
