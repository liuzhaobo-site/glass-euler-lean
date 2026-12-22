import Next.SlabProfile
import Next.SliceEntropy

namespace Glass

def SignedMotion (f : SliceFront) (v : ℝ) : Prop := f.Moves 0 v

/-- Normalizing space preserves each family's direction and divides
the speed cap by the spatial length. -/
theorem scaled_flight (b : SlabData) (i : Fin b.m) {S L l r : ℝ}
    (hL : 0 < L) (ho : l ≤ r) (hv : |b.s i| ≤ S)
    (hm : SignedMotion (b.f i) (b.s i)) :
    (b.f i).Moves (slabPos b l i / L) (slabPos b r i / L) ∧
    |slabPos b l i / L - slabPos b r i / L| ≤ S/L * (r-l) := by
  unfold slabPos
  constructor
  · have right (h : 0 ≤ b.s i) : (b.a i + b.s i*l)/L ≤ (b.a i + b.s i*r)/L :=
      div_le_div_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_left ho h) _) hL.le
    have left (h : b.s i ≤ 0) : (b.a i + b.s i*r)/L ≤ (b.a i + b.s i*l)/L :=
      div_le_div_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonpos_left ho h) _) hL.le
    unfold SignedMotion at hm
    cases hf : b.f i with
    | auxiliary _ =>
      rw [hf] at hm
      exact right hm
    | wave p j σ =>
      rw [hf] at hm
      simp only [SliceFront.Moves] at hm ⊢
      split_ifs at hm ⊢
      · exact left hm
      · simp [hm]
      · exact right hm
  · rw [abs_sub_comm, ← sub_div, add_sub_add_left_eq_sub, ← mul_sub, abs_div, abs_mul,
      abs_of_pos hL, abs_of_nonneg (sub_nonneg.mpr ho), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr ho)) hL.le

end Glass
