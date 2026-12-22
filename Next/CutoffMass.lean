import Next.PrefixMass
import Next.GenerationCharge
import Mathlib.Tactic.Linarith

open Finset
namespace Glass.MeetingOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} {L R : ℕ → Finset ι}

/-- Assigning a front the minimum order of its labels suffices: a new
label is at most one generation above the higher incoming front order. -/
theorem cutoff_mass (H : MeetingOrder ι N L R) (w : ι → ℝ) (g : ι → ℕ)
    (hw : ∀ i, 0 ≤ w i) {C : ℝ} (hc : 0 ≤ C) (hs : 8*C*H.stock w 0 ≤ 1)
    (hborn : ∀ i, H.born i ≤ N) (hz : ∀ i, H.born i = 0 → g i = 0)
    (hcost : ∀ k < N, (∑ i ∈ univ.filter (fun i => H.born i = k+1), w i) ≤
      C * (∑ i ∈ L k, w i) * (∑ j ∈ R k, w j))
    (horder : ∀ k < N, ∀ i, H.born i = k+1 → ∀ l ∈ L k, ∀ m ∈ R k,
      g i ≤ max (g l) (g m) + 1) :
    (∑ i, w i) ≤ 2*H.stock w 0 ∧ ∀ r : ℕ,
      (∑ i ∈ univ.filter (fun i => r ≤ g i), w i) ≤ (1/2:ℝ)^r * (2*H.stock w 0) := by
  classical
  have htot : H.stock w N = ∑ i, w i := by simp [stock,hborn]
  have h₁ := (H.prefix_mass w hw hc hs hcost N le_rfl).2.1
  have h₂ : (∑ i, w i) ≤ 2*H.stock w 0 := by
    rw [htot] at h₁
    linarith only [h₁,(H.moving_le w hw 0).1]
  have hn : 0 ≤ ∑ i, w i := sum_nonneg (fun i _ => hw i)
  have hr : 2*C*(∑ i, w i) ≤ 1/2 := by
    linarith only [mul_le_mul_of_nonneg_left h₂ hc,hs]
  refine ⟨h₂,?_⟩
  intro r
  refine (H.generation_decay w g hw hc hborn hz ?_ r).trans
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hr _) h₂ hn (by positivity))
  intro d
  let S := (range N).filter (fun k => ∃ i, H.born i = k+1 ∧ d+1 ≤ g i)
  have hS (k : ℕ) (hk : k ∈ S) := mem_range.mp (mem_filter.mp hk).1
  refine ⟨S,hS,?_,?_,?_⟩
  · intro k hk l hl m hm
    obtain ⟨i,hi,hg⟩ := (mem_filter.mp hk).2
    have hh := horder k (hS k hk) i hi l hl m hm
    omega
  · intro k hk i hi hg
    exact mem_filter.mpr ⟨mem_range.mpr hk,i,hi,hg⟩
  · intro k hk
    exact (sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩)
      (fun i _ _ => hw i)).trans (hcost k (hS k hk))

end Glass.MeetingOrder

