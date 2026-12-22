import Next.SlicePairs

/-! §§7.3, 8.4. A single bracket involves only two labels.
The estimates do not depend on the number of labels. -/
noncomputable section
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

private def MixEstimate {E : Type} [NormedAddCommGroup E] (x x' : E) (B δ : ℝ) : Prop :=
  ‖x‖ ≤ B ∧ ‖x'‖ ≤ B ∧ ‖x-x'‖ ≤ δ

private theorem MixEstimate.sub {E : Type} [NormedAddCommGroup E] {x x' y y' : E}
    {B δ : ℝ} (hx : MixEstimate x x' B δ) (hy : MixEstimate y y' B δ) :
    MixEstimate (x-y) (x'-y') (B+B) (δ+δ) := by
  refine ⟨(norm_sub_le _ _).trans (add_le_add hx.1 hy.1),
    (norm_sub_le _ _).trans (add_le_add hx.2.1 hy.2.1),?_⟩
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (add_le_add hx.2.2 hy.2.2)

private theorem MixEstimate.mul {E : Type} [NormedRing E] {x x' y y' : E}
    {A B δ η : ℝ} (hx : MixEstimate x x' A δ) (hy : MixEstimate y y' B η) :
    MixEstimate (x*y) (x'*y') (A*B) (A*η+δ*B) := by
  have ha := (norm_nonneg _).trans hx.1
  refine ⟨(norm_mul_le _ _).trans (mul_le_mul hx.1 hy.1 (norm_nonneg _) ha),
    (norm_mul_le _ _).trans (mul_le_mul hx.2.1 hy.2.1 (norm_nonneg _) ha),?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (x*y') _).trans ?_
  rw [← mul_sub,← sub_mul]
  exact add_le_add ((norm_mul_le _ _).trans (mul_le_mul hx.1 hy.2.2 (norm_nonneg _) ha))
    ((norm_mul_le _ _).trans (mul_le_mul hx.2.2 hy.2.1 (norm_nonneg _)
      ((norm_nonneg _).trans hx.2.2)))

private theorem MixEstimate.smul {x x' A B δ η : ℝ} {y y' : GasMatrix}
    (hx : MixEstimate x x' A δ) (hy : MixEstimate y y' B η) :
    MixEstimate (x • y) (x' • y') (A*B) (A*η+δ*B) := by
  have ha := (norm_nonneg _).trans hx.1
  refine ⟨(norm_smul _ _).trans_le (mul_le_mul hx.1 hy.1 (norm_nonneg _) ha),
    (norm_smul _ _).trans_le (mul_le_mul hx.2.1 hy.2.1 (norm_nonneg _) ha),?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (x • y') _).trans ?_
  rw [← smul_sub,← sub_smul,norm_smul,norm_smul]
  exact add_le_add (mul_le_mul hx.1 hy.2.2 (norm_nonneg _) ha)
    (mul_le_mul hx.2.2 hy.2.1 (norm_nonneg _) ((norm_nonneg _).trans hx.2.2))

variable {ι : Type} {B : ℝ}

private theorem mixB_estimate {w w' ε : ℝ} {q q' v v' : ι → ℝ} {R R' : ι → GasMatrix}
    (hw : MixEstimate w w' B ε) (hq : ∀ i, MixEstimate (q i) (q' i) B ε)
    (hv : ∀ i, MixEstimate (v i) (v' i) B ε) (hr : ∀ i, MixEstimate (R i) (R' i) B ε)
    (i j : ι) :
    MixEstimate (mixB w q v R i j) (mixB w' q' v' R' i j) (4*B^6) (24*B^5*ε) := by
  have hs := ((hw.mul ((hv i).sub (hv j))).mul (hq i)).mul (hq j)
  have hb := ((hr i).mul (hr j)).sub ((hr j).mul (hr i))
  unfold mixB gasBracket
  convert hs.smul hb using 1 <;> ring

theorem mixB_bound (hB : 0 ≤ B) (w : ℝ) (q v : ι → ℝ) (R : ι → GasMatrix)
    (hw : |w| ≤ B) (hq : ∀ i, |q i| ≤ B) (hv : ∀ i, |v i| ≤ B)
    (hr : ∀ i, ‖R i‖ ≤ B) (i j : ι) : ‖mixB w q v R i j‖ ≤ 4*B^6 := by
  have h {E : Type} [NormedAddCommGroup E] {x : E} (hx : ‖x‖ ≤ B) :
      MixEstimate x 0 B B := ⟨hx,by simpa using hB,by simpa using hx⟩
  simp only [← Real.norm_eq_abs] at hw hq hv
  exact (mixB_estimate (q' := 0) (v' := 0) (R' := 0) (h hw)
    (fun k => h (hq k)) (fun k => h (hv k)) (fun k => h (hr k)) i j).1

theorem mixB_lip (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ (w w' : ℝ) (q q' v v' : ι → ℝ) (R R' : ι → GasMatrix),
      |w| ≤ B → |w'| ≤ B → (∀ i, |q i| ≤ B) → (∀ i, |q' i| ≤ B) →
      (∀ i, |v i| ≤ B) → (∀ i, |v' i| ≤ B) → (∀ i, ‖R i‖ ≤ B) → (∀ i, ‖R' i‖ ≤ B) →
      ∀ ε : ℝ, 0 ≤ ε → |w-w'| ≤ ε → (∀ i, |q i-q' i| ≤ ε) →
      (∀ i, |v i-v' i| ≤ ε) → (∀ i, ‖R i-R' i‖ ≤ ε) →
      ∀ i j, ‖mixB w q v R i j - mixB w' q' v' R' i j‖ ≤ K*ε := by
  refine ⟨24*B^5+1,by positivity,?_⟩
  intro w w' q q' v v' R R' hw hw' hq hq' hv hv' hr hr' ε he dw dq dv dr i j
  simp only [← Real.norm_eq_abs] at hw hw' hq hq' hv hv' dw dq dv
  have h := mixB_estimate (w := w) (w' := w') (q := q) (q' := q') (v := v) (v' := v')
    (R := R) (R' := R') (B := B) (ε := ε) ⟨hw,hw',dw⟩
    (fun k => ⟨hq k,hq' k,dq k⟩) (fun k => ⟨hv k,hv' k,dv k⟩)
    (fun k => ⟨hr k,hr' k,dr k⟩) i j
  exact h.2.2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he)

end Glass
