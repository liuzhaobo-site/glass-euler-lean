import Paper.Sections.Schedule
import Paper.Sections.Match

/-! §9.2. The radial mass update for the targets of one generation.
For nonnegative data the sum of the requested masses is their ℓ¹ norm. -/
noncomputable section
open Real
namespace Glass

variable {ι : Type*} [Fintype ι] {W : ι → ℝ} {M A c b C : ℝ}

def scaledTarget (W : ι → ℝ) (M : ℝ) (i : ι) : ℝ :=
  M / max M (∑ j, W j / M) * (W i / M)

/-- On a numbered list of cells this is exactly the projection used in §6. -/
theorem scaledTarget_eq_radial {n : ℕ} {W : Fin n → ℝ}
    (hM : 0 < M) (hW : ∀ i, 0 ≤ W i) :
    WithLp.toLp 1 (scaledTarget W M) =
      radial M (WithLp.toLp 1 (fun i => W i / M) : Strengths n) := by
  let a : Strengths n := WithLp.toLp 1 fun i => W i / M
  have ha : ‖a‖ = ∑ i, W i / M := by
    rw [strengths_norm]
    exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (div_nonneg (hW i) hM.le)
  change _ = radial M a
  rw [radial,ha]
  rfl

theorem scaledTarget_continuous (hM : 0 < M) :
    Continuous (fun W : ι → ℝ => scaledTarget W M) := by
  have hi (i : ι) : Continuous (fun W : ι → ℝ => W i / M) :=
    (show Continuous (fun W : ι → ℝ => W i) from continuous_apply i).div_const M
  have hs : Continuous (fun W : ι → ℝ => ∑ i, W i / M) :=
    continuous_finsetSum _ (fun i _ => hi i)
  have hf : Continuous (fun W : ι → ℝ => M / max M (∑ i, W i / M)) :=
    continuous_const.div (continuous_const.max hs) (fun _ =>
      (hM.trans_le (le_max_left _ _)).ne')
  exact continuous_pi fun i => hf.mul (hi i)

theorem scaledTarget_div (hM : 0 < M) (W : ι → ℝ) (i : ι) :
    scaledTarget W M i = W i / max M (∑ j, W j / M) := by
  have hd : 0 < max M (∑ j, W j / M) := hM.trans_le (le_max_left _ _)
  unfold scaledTarget
  field_simp

theorem scaledTarget_nonneg (hM : 0 < M) (hW : ∀ i, 0 ≤ W i) (i : ι) :
    0 ≤ scaledTarget W M i := by
  rw [scaledTarget_div hM]
  exact div_nonneg (hW i) (hM.le.trans (le_max_left _ _))

theorem scaledTarget_le (hM : 0 < M) (hW : ∀ i, 0 ≤ W i) (i : ι) :
    scaledTarget W M i ≤ W i / M := by
  rw [scaledTarget_div hM]
  exact div_le_div_of_nonneg_left (hW i) hM (le_max_left _ _)

theorem scaledTarget_id (hM : 0 < M) (ht : (∑ i, W i / M) ≤ M) (i : ι) :
    scaledTarget W M i = W i / M := by
  rw [scaledTarget_div hM,max_eq_left ht]

theorem scaledTarget_sum_eq (hM : 0 < M) (W : ι → ℝ) :
    (∑ i, scaledTarget W M i) = min M (∑ i, W i / M) := by
  unfold scaledTarget
  rw [← Finset.mul_sum]
  rcases le_total (∑ i, W i / M) M with h | h
  · rw [max_eq_left h,div_self hM.ne',one_mul,min_eq_right h]
  · rw [max_eq_right h,div_mul_cancel₀ _ (hM.trans_le h).ne',min_eq_left h]

theorem scaledTarget_sum (hM : 0 < M) (W : ι → ℝ) :
    (∑ i, scaledTarget W M i) ≤ M := by
  rw [scaledTarget_sum_eq hM]
  exact min_le_left _ _

theorem scaledTarget_lower (hM : 0 < M) (hW : ∀ i, 0 ≤ W i)
    (hA : 1 ≤ A) (ht : (∑ i, W i) ≤ A*M^2) (i : ι) :
    W i / (A*M) ≤ scaledTarget W M i := by
  rw [scaledTarget_div hM]
  apply div_le_div_of_nonneg_left (hW i) (hM.trans_le (le_max_left _ _))
  refine max_le (le_mul_of_one_le_left hM.le hA) ?_
  rw [← Finset.sum_div,div_le_iff₀ hM,mul_assoc,← pow_two]
  exact ht

theorem generation_target_bound (hc : 0 < c) {n : ℕ} (W : ℕ → ι → ℝ)
    (hbase : (∑ i, W 0 i) ≤ c*b^6)
    (hshare : ∀ j, j+1 < n → (∑ i, W (j+1) i) ≤ C*(generationMass c b j)^2)
    (j : ℕ) (hj : j < n) :
    (∑ i, W j i) ≤ max 1 (4096*C)*(generationMass c b j)^2 := by
  cases j with
  | zero =>
    have h₀ : (generationMass c b 0)^2 = c*b^6 := by
      rw [generationMass,pow_zero,div_one,mul_pow,sq_sqrt hc.le]
      ring
    exact (hbase.trans_eq h₀.symm).trans
      (le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _))
  | succ j =>
    calc
      _ ≤ C*(generationMass c b j)^2 := hshare j hj
      _ = 4096*C*(generationMass c b (j+1))^2 := by rw [generation_next c b j]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- The lower factor is independent of the number of cells, c, b and n. -/
theorem generation_target_lower (hc : 0 < c) (hb : 0 < b) {n : ℕ}
    (W : ℕ → ι → ℝ) (hw : ∀ j < n, ∀ i, 0 ≤ W j i)
    (hbase : (∑ i, W 0 i) ≤ c*b^6)
    (hshare : ∀ j, j+1 < n → (∑ i, W (j+1) i) ≤ C*(generationMass c b j)^2)
    (j : ℕ) (hj : j < n) (i : ι) :
    W j i / (max 1 (4096*C)*generationMass c b j) ≤
      scaledTarget (W j) (generationMass c b j) i := by
  have hM : 0 < generationMass c b j := by unfold generationMass; positivity
  exact scaledTarget_lower hM (hw j hj) (le_max_left _ _)
    (generation_target_bound hc W hbase hshare j hj) i

end Glass
