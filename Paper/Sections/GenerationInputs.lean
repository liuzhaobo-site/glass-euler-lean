import Paper.Sections.BookFields
import Paper.Sections.Schedule
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators

/-! §9. The initial bookkeeping is independent of the sizes of the
compensator and ordinary launch sets. Only principal d labels are counted. -/
open Set Finset
namespace Glass

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H c b : ℝ} {n N : ℕ}
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}

/-- The none fibers are the compensators in a and the ordinary launches in d.
The generation indices run from 0 through n-1. -/
def GenerationInputs (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)
    (c b : ℝ) (n N : ℕ) : Prop :=
  (∀ r, k.m r 0 = 0) ∧
  ∃ (g : ι → Option (Fin n)) (p : κ → Option (Fin n)),
    (∑ l with g l = none, a.m l 0) ≤ generationMass c b 0 ∧
    (∀ j : Fin n, (∑ l with g l = some j, a.m l 0) ≤ generationMass c b j.val) ∧
    (∀ i, p i = none → d.m i 0 = 0) ∧
    (∀ (j : Fin n) i, p i = some j → d.m i 0 = b / 4^j.val) ∧
    ∀ j : Fin n, (univ.filter fun i => p i = some j).card ≤ N * 2^j.val

private theorem generation_partition {α : Type} [Fintype α]
    (g : α → Option (Fin n)) (m : α → ℝ) :
    (∑ i, m i) = (∑ i with g i = none, m i) +
      ∑ j : Fin n, ∑ i with g i = some j, m i := by
  rw [← sum_fiberwise univ g m,Fintype.sum_option]

omit [Fintype ν] in
theorem GenerationInputs.acoustic (h : GenerationInputs a d k c b n N) (hb : 0 ≤ b) :
    a.total 0 ≤ 3*generationMass c b 0 ∧ d.total 0 ≤ 2*N*b := by
  obtain ⟨_,g,p,hg,hj,hz,hd,hn⟩ := h
  have ht : (∑ j : Fin n, generationMass c b j.val) ≤ 2 * generationMass c b 0 := by
    rw [Fin.sum_univ_eq_sum_range (generationMass c b)]
    simpa only [zero_add] using generation_tail (c := c) hb 0 n
  have hs : (∑ j : Fin n, (1/2:ℝ)^j.val) ≤ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (1/2:ℝ)^j)]
    linarith only [geom_sum_mul_neg (1/2:ℝ) n,show 0 ≤ (1/2:ℝ)^n by positivity]
  have hsum (j : Fin n) :
      (∑ i with p i = some j, d.m i 0) ≤ (N:ℝ)*b * (1/2:ℝ)^j.val := by
    calc
      _ = ∑ _i ∈ univ.filter (fun i => p i = some j), b / 4^j.val :=
        sum_congr rfl fun i hi => hd j i (mem_filter.mp hi).2
      _ = ((univ.filter fun i => p i = some j).card : ℝ) * (b / 4^j.val) := by
        rw [sum_const,nsmul_eq_mul]
      _ ≤ (N:ℝ)*2^j.val * (b / 4^j.val) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn j) (by positivity)
      _ = _ := by
        rw [show (1/2:ℝ) = 2/4 by norm_num,div_pow]
        ring
  constructor
  · have he : a.total 0 = ∑ i, a.m i 0 := by simp [TrialBand.total,runningMass]
    rw [he,generation_partition g]
    exact (add_le_add hg ((sum_le_sum fun j _ => hj j).trans ht)).trans_eq (by ring)
  · have he : d.total 0 = ∑ i, d.m i 0 := by simp [TrialBand.total,runningMass]
    have hz' : (∑ i with p i = none, d.m i 0) = 0 :=
      sum_eq_zero fun i hi => hz i (mem_filter.mp hi).2
    rw [he,generation_partition p,hz',zero_add]
    apply (sum_le_sum fun j _ => hsum j).trans
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)

theorem GenerationInputs.bounds (h : GenerationInputs a d k c b n N)
    (hb : b ∈ Icc (0:ℝ) 1) (hc : c ≤ 1) :
    a.total 0 ≤ 3*generationMass c b 0 ∧ bandsMass a d k 0 ≤ (3+2*(N:ℝ))*b := by
  obtain ⟨ha,hd⟩ := h.acoustic hb.1
  have hk : k.total 0 = 0 := by simp [TrialBand.total,runningMass,h.1]
  have h₀ : generationMass c b 0 ≤ b := by
    rw [generationMass,pow_zero,div_one]
    exact (mul_le_of_le_one_left (pow_nonneg hb.1 _) (Real.sqrt_le_one.mpr hc)).trans
      (pow_le_of_le_one hb.1 hb.2 (by decide))
  refine ⟨ha,?_⟩
  rw [bandsMass,hk]
  linarith only [ha,hd,h₀]

end Glass
