import Paper.Sections.DyadicHit
import Paper.Sections.Schedule
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Card

/-! §9. Count distinct principal d starts, including both endpoints
of the extended launch grid. -/
open Set
namespace Glass

theorem dyadic_count {κ : Type} (s : Finset κ) {Y : κ → ℝ} (H : ℝ) (j : ℕ)
    (he : ∀ i ∈ s, ∃ y ∈ Icc (-1:ℝ) 2, Y i = dyadic H j y)
    (hi : Set.InjOn Y ↑s) : s.card ≤ 4 * 2^j := by
  classical
  let S := Finset.Icc (-(2:ℤ)^j) (2*2^j)
  have hsub : s.image Y ⊆ S.image (startD H j) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,heq⟩ := he i hi
    have h₀ : 0 ≤ (2:ℝ)^j := by positivity
    refine Finset.mem_image.mpr ⟨⌊(2:ℝ)^j*y⌋,Finset.mem_Icc.mpr ⟨?_,?_⟩,heq.symm⟩
    · apply Int.le_floor.mpr
      push_cast
      simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left hy.1 h₀
    · have h := (Int.floor_le ((2:ℝ)^j*y)).trans (mul_le_mul_of_nonneg_left hy.2 h₀)
      rw [mul_comm ((2:ℝ)^j) 2] at h
      exact_mod_cast h
  calc
    s.card = (s.image Y).card := (Finset.card_image_of_injOn hi).symm
    _ ≤ (S.image (startD H j)).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ ≤ 4 * 2^j := by
      unfold S
      rw [Int.card_Icc]
      have hp : 0 < (2:ℕ)^j := by positivity
      rw [show (2:ℤ)^j = ((2:ℕ)^j : ℤ) by norm_cast]
      omega

theorem dyadic_positions {κ : Type} (s : Finset κ) {Y : κ → ℝ} (H : ℝ) (j : ℕ)
    (he : ∀ i ∈ s, ∃ y ∈ Icc (-1:ℝ) 2, Y i = dyadic H j y) :
    ∀ i ∈ s, |Y i-H/2| ≤ 176 := by
  intro i hi
  obtain ⟨y,hy,h⟩ := he i hi
  rw [h]
  obtain ⟨hl,hu⟩ := abs_le.mp (dyadic_offset H j hy)
  rw [abs_le]
  constructor <;> linarith only [hl,hu,hy.1,hy.2]

end Glass
