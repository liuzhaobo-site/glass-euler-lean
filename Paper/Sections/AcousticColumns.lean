import Paper.Sections.ColumnIntegral
import Paper.Sections.UniformInverse

/-! Uniformity in the number of leaves is essential in the mass allocation.
The constant below depends only on the gas, reference and reconstruction
constant. No lower bound on a leaf mass is used. -/
open Set MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
set_option backward.isDefEq.respectTransparency false

theorem acoustic_columns {γ : ℝ} (hg : 1 < γ) {P : GasMatrix} (hP : IsUnit P)
    {C : ℝ} (hC : 0 < C) :
    ∃ r c L : ℝ, 0 < r ∧ 0 < c ∧ 0 < L ∧
    ∀ A : GasMatrix, ‖A-P‖ ≤ r → ∀ V : ℝ, 0 ≤ V → V ≤ c →
    ∀ Z : ℝ → GasMatrix, Continuous Z → (∀ x, ‖Z x-A‖ ≤ C*V) →
    ∀ ε : ℝ, ε = -1 ∨ ε = 1 →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → ι → ℝ) (m : ι → ℝ),
      (∀ i j, p i j ∈ Icc (0:ℝ) 1) → (∀ i, 0 ≤ m i) → (∑ i, m i) ≤ 2*V →
    ∀ φ : ι → ℝ → ℝ, (∀ i, Integrable (φ i)) → (∀ i x, 0 ≤ φ i x) →
      (∀ i, (∫ x, φ i x) = 1) → ∀ l : ι,
    let D := fun x => deriv (fun t => blendField γ ε p φ (Function.update m l t) x) (m l)
    Integrable (fun x => Z x * D x * (Z x)⁻¹) ∧
    ‖(∫ x, Z x * D x * (Z x)⁻¹) - A * gasGenerator γ (-ε) 0 (-1) * A⁻¹‖ ≤ L*V := by
  obtain ⟨d,B,hd,_,hB,hu⟩ := uniform_inverse hP
  obtain ⟨K,hK,hG,_⟩ := generator_bound hg
  let W := max B K
  have hw : 1 ≤ W := hB.trans (le_max_left ..)
  have hw' : 0 < W := lt_of_lt_of_le zero_lt_one hw
  refine ⟨d/2,min (1/2) (d/2/C),8*W^2*K+2*W^4*C,by positivity,by positivity,by positivity,?_⟩
  intro A hA V hv hs Z hc hz ε he ι inst dec p m hp hm hsum φ hi hn hφ l
  have h₁ : V ≤ 1/2 := (le_min_iff.mp hs).1
  have h₂ := (le_div_iff₀ hC).mp (le_min_iff.mp hs).2
  have hz' (x) := hu (Z x) (by
    have h := norm_sub_le_norm_sub_add_norm_sub (Z x) A P
    linarith [hz x])
  obtain ⟨ha,ha₁,ha₂⟩ := hu A (by linarith)
  obtain ⟨hD,hη⟩ := column_integral_bound hg hK.le
    (fun y hy => (hG ε he y hy).2) hp hm hsum (by linarith) l hi hn hφ
  obtain ⟨hi',h⟩ := conjugate_column hw ha (fun x => (hz' x).1) hc
    (ha₁.trans (le_max_left ..)) (ha₂.trans (le_max_left ..))
    ((hG ε he 0 ⟨le_rfl,zero_le_one⟩).1.trans (le_max_right ..))
    (fun x => (hz' x).2.1.trans (le_max_left ..))
    (fun x => (hz' x).2.2.trans (le_max_left ..)) hz hD (hi l) (hn l) (hφ l) hη
  dsimp only
  simp_rw [fun x => (blendField_partial hg ε p φ m l x).deriv,←shockField_zero hg]
  refine ⟨hi',h.trans ?_⟩
  have hsq : V^2 ≤ V := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ W^2*K)]

end Glass
