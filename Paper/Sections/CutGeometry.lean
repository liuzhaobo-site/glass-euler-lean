import Paper.Defs.Gas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Order.Lattice

/-! §7.2. Gap test and sizes of rigidly translating groups.
The separation bound uses preserved spacing at the cut, not the later motion
of two distinct groups. -/
noncomputable section
open Real Set
namespace Glass

private theorem gapIndices {l m : ℕ} (h : l < m) : (Finset.Ico l m).Nonempty :=
  ⟨l, Finset.mem_Ico.mpr ⟨le_rfl,h⟩⟩

def initialGap (Y : ℕ → ℝ) (l m : ℕ) (h : l < m) : ℝ :=
  (Finset.Ico l m).sup' (gapIndices h) (fun j => Y (j+1) - Y j)

variable {Y X : ℕ → ℝ} {l m N : ℕ} {ω H s B : ℝ}

theorem initialGap_lt_iff (Y : ℕ → ℝ) (h : l < m) (t : ℝ) :
    initialGap Y l m h < t ↔ ∀ j, l ≤ j → j < m → Y (j+1) - Y j < t := by
  exact (Finset.sup'_lt_iff (gapIndices h) (a := t) (f := fun j => Y (j+1) - Y j)).trans
    (by simp only [Finset.mem_Ico, and_imp])

theorem initialGap_continuous (h : l < m) :
    Continuous (fun Y : ℕ → ℝ => initialGap Y l m h) := by
  unfold initialGap
  exact Continuous.finset_sup'_apply (f := fun j (Y : ℕ → ℝ) => Y (j+1) - Y j)
    _ (fun j _ => (continuous_apply _).sub (continuous_apply _))

theorem initialGap_le (hY : Monotone Y) (h : l < m) :
    initialGap Y l m h ≤ Y m - Y l := by
  apply (Finset.sup'_le_iff (gapIndices h) (fun j => Y (j+1) - Y j)).mpr
  intro j hj
  obtain ⟨hl,hm⟩ := Finset.mem_Ico.mp hj
  exact sub_le_sub (hY (Nat.succ_le_of_lt hm)) (hY hl)

theorem span_le_initialGap (Y : ℕ → ℝ) (h : l < m) :
    Y m - Y l ≤ ((m-l : ℕ) : ℝ) * initialGap Y l m h := by
  calc
    _ = ∑ j ∈ Finset.Ico l m, (Y (j+1) - Y j) := (Finset.sum_Ico_sub Y h.le).symm
    _ ≤ ∑ _j ∈ Finset.Ico l m, initialGap Y l m h :=
      Finset.sum_le_sum fun j hj => Finset.le_sup' (fun i => Y (i+1) - Y i) hj
    _ = _ := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

theorem cut_separation (hY : Monotone Y) (h : l < m)
    (hs : s ∈ Icc 0 H) (hH : H * √ω ≤ 1/2)
    (hcut : ω^4 * (1-s*√ω) ≤ initialGap Y l m h)
    (hkeep : X m - X l = Y m - Y l) :
    ω^4 / 2 ≤ X m - X l := by
  rw [hkeep]
  apply le_trans _ (hcut.trans (initialGap_le hY h))
  have ht := (mul_le_mul_of_nonneg_right hs.2 (sqrt_nonneg ω)).trans hH
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ ω^4 by positivity)]

theorem cut_group_bound (h : l < m) (hs : 0 ≤ s)
    (hgroup : initialGap Y l m h < ω^4 * (1-s*√ω))
    (hN : m-l ≤ N) (hB : N * ω^2 ≤ B) (hkeep : X m - X l = Y m - Y l) :
    X m - X l ≤ B * ω^2 := by
  have hg : initialGap Y l m h ≤ ω^4 := hgroup.le.trans
    (mul_le_of_le_one_right (by positivity) (sub_le_self _ (mul_nonneg hs (sqrt_nonneg _))))
  calc
    _ = Y m - Y l := hkeep
    _ ≤ ((m-l : ℕ) : ℝ) * initialGap Y l m h := span_le_initialGap Y h
    _ ≤ ((m-l : ℕ) : ℝ) * ω^4 := mul_le_mul_of_nonneg_left hg (by positivity)
    _ ≤ N * ω^4 := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by positivity)
    _ = N * ω^2 * ω^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hB (sq_nonneg _)

/-- Length of the full envelope, including the gaps between the shapes. -/
theorem cut_envelope_span (h : l < m) (hs : 0 ≤ s)
    (hω : 0 < ω) (hw : ω ≤ 1) (hgroup : initialGap Y l m h < ω^4 * (1-s*√ω))
    (hN : m-l ≤ N) (hB : N * ω^2 ≤ B) (hkeep : X m - X l = Y m - Y l) :
    X m + ω^5 - (X l - ω^5) ≤ (B+2) * ω^2 := by
  have hp : ω^5 ≤ ω^2 := pow_le_pow_of_le_one hω.le hw (by decide)
  linarith only [hp,cut_group_bound h hs hgroup hN hB hkeep]

/-- All points covered by any two translated leaf shapes in the group.
The bound also holds when some masses are zero or centres coincide. -/
theorem cut_envelope (hY : Monotone Y) (h : l < m) (hs : 0 ≤ s)
    (hω : 0 < ω) (hw : ω ≤ 1) (hgroup : initialGap Y l m h < ω^4 * (1-s*√ω))
    (hN : m-l ≤ N) (hB : N * ω^2 ≤ B) {a : ℝ}
    (hshift : ∀ j ∈ Icc l m, X j = Y j + a)
    {i j : ℕ} (hi : i ∈ Icc l m) (hj : j ∈ Icc l m)
    {x y : ℝ} (hx : x ∈ Icc (X i - ω^5) (X i + ω^5))
    (hy : y ∈ Icc (X j - ω^5) (X j + ω^5)) :
    |x-y| ≤ (B+2) * ω^2 := by
  have hkeep : X m - X l = Y m - Y l := by
    rw [hshift m (right_mem_Icc.mpr h.le), hshift l (left_mem_Icc.mpr h.le)]
    ring
  have hc := cut_envelope_span h hs hω hw hgroup hN hB hkeep
  have he (k : ℕ) (hk : k ∈ Icc l m) : X k ∈ Icc (X l) (X m) := by
    rw [hshift k hk,hshift l (left_mem_Icc.mpr h.le),hshift m (right_mem_Icc.mpr h.le)]
    exact ⟨add_le_add_left (hY hk.1) _, add_le_add_left (hY hk.2) _⟩
  apply abs_sub_le_iff.mpr
  constructor
  · linarith only [hx.2,hy.1,(he i hi).2,(he j hj).1,hc]
  · linarith only [hy.2,hx.1,(he j hj).2,(he i hi).1,hc]

theorem singleton_envelope (hω : 0 < ω) (hw : ω ≤ 1) {c x y : ℝ}
    (hx : x ∈ Icc (c - ω^5) (c + ω^5)) (hy : y ∈ Icc (c - ω^5) (c + ω^5)) :
    |x-y| ≤ 2 * ω^2 := by
  have hp : ω^5 ≤ ω^2 := pow_le_pow_of_le_one hω.le hw (by decide)
  exact abs_sub_le_iff.mpr ⟨by linarith [hx.2,hy.1], by linarith [hy.2,hx.1]⟩

end Glass
