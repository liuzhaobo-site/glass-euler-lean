import Next.SlicePairs
import Paper.Sections.SpatialVariation
import Paper.Sections.MixIncrement

/-! §§7.2–8.4. Stability of the integrated columns for two spatial
profiles. The differences of the profiles and inverses are uniform,
whereas the generator difference only needs an L¹ bound. -/
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {M ε δ B : ℝ} {Z Y D E : ℝ → GasMatrix} {R S : GasMatrix} {φ ψ : ℝ → ℝ}

private theorem triple_bound {A C T : GasMatrix} {a c t : ℝ}
    (hA : ‖A‖ ≤ a) (hC : ‖C‖ ≤ c) (hT : ‖T‖ ≤ t) :
    ‖A * C * T‖ ≤ a * c * t := by
  have ha := (norm_nonneg _).trans hA
  have hc := (norm_nonneg _).trans hC
  exact (norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul hA hC (norm_nonneg _) ha))
    hT (norm_nonneg _) (mul_nonneg ha hc))

theorem conjugate_change (hZ : Continuous Z) (hY : Continuous Y)
    (huZ : ∀ x, IsUnit (Z x)) (huY : ∀ x, IsUnit (Y x))
    (hZ₁ : ∀ x, ‖Z x‖ ≤ M) (hZ₂ : ∀ x, ‖(Z x)⁻¹‖ ≤ M)
    (hY₁ : ∀ x, ‖Y x‖ ≤ M) (hY₂ : ∀ x, ‖(Y x)⁻¹‖ ≤ M)
    (hD : Integrable D) (hE : Integrable E)
    (hd : ∀ x, ‖Z x - Y x‖ ≤ ε) (hi : ∀ x, ‖(Z x)⁻¹ - (Y x)⁻¹‖ ≤ ε)
    (hB : (∫ x, ‖E x‖) ≤ B) (hδ : (∫ x, ‖D x - E x‖) ≤ δ) :
    ‖(∫ x, Z x * D x * (Z x)⁻¹) - (∫ x, Y x * E x * (Y x)⁻¹)‖ ≤
      M^2 * δ + 2*M*ε * B := by
  have hM := (norm_nonneg _).trans (hZ₁ 0)
  have he := (norm_nonneg _).trans (hd 0)
  have h₁ := (conjugate_variation hZ huZ hZ₁ hZ₂ hD le_rfl).1
  have h₂ := (conjugate_variation hY huY hY₁ hY₂ hE hB).1
  have hf := (hD.sub hE).norm.const_mul (M^2)
  have hg := hE.norm.const_mul (2*M*ε)
  rw [← integral_sub h₁ h₂]
  apply le_trans (norm_integral_le_of_norm_le (hf.add hg) _)
  · simp only [Pi.add_apply]
    rw [integral_add hf hg, integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hδ (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hB (by positivity))
  · refine ae_of_all _ fun x => ?_
    have ha := triple_bound (hZ₁ x) (le_refl ‖D x - E x‖) (hZ₂ x)
    have hb := triple_bound (hd x) (le_refl ‖E x‖) (hZ₂ x)
    have hc := triple_bound (hY₁ x) (le_refl ‖E x‖) (hi x)
    have h := (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ha hb)) hc)
    simp only [Pi.add_apply, Pi.sub_apply, mul_sub, sub_mul, sub_add_sub_cancel] at h ⊢
    exact h.trans_eq (by ring)

/-- Both kernels have unit integral. Only the second must be nonnegative. -/
theorem ordinaryColumn_change (hZ : Continuous Z) (hY : Continuous Y)
    (huZ : ∀ x, IsUnit (Z x)) (huY : ∀ x, IsUnit (Y x))
    (hZ₁ : ∀ x, ‖Z x‖ ≤ M) (hZ₂ : ∀ x, ‖(Z x)⁻¹‖ ≤ M)
    (hY₁ : ∀ x, ‖Y x‖ ≤ M) (hY₂ : ∀ x, ‖(Y x)⁻¹‖ ≤ M)
    (hR : ‖R‖ ≤ M) (hS : ‖S‖ ≤ M) (hp : (∫ x, φ x) = 1) (hq : (∫ x, ψ x) = 1)
    (hn : ∀ x, 0 ≤ ψ x)
    (hd : ∀ x, ‖Z x - Y x‖ ≤ ε) (hi : ∀ x, ‖(Z x)⁻¹ - (Y x)⁻¹‖ ≤ ε)
    (hr : ‖R - S‖ ≤ ε) (hδ : (∫ x, |φ x - ψ x|) ≤ ε) :
    ‖ordinaryColumn Z φ R - ordinaryColumn Y ψ S‖ ≤ (M^3 + 3*M^2) * ε := by
  have hf := integrable_of_integral_eq_one hp
  have hg := integrable_of_integral_eq_one hq
  have hB : (∫ x, ‖ψ x • S‖) ≤ M := by
    simp only [norm_smul, Real.norm_of_nonneg (hn _)]
    rwa [integral_mul_const, hq, one_mul]
  have he : (∫ x, ‖φ x • R - ψ x • S‖) ≤ (M+1)*ε := by
    have h := mix_increment (ι := Unit) (q := fun _ => φ) (p := fun _ => ψ)
      (R := fun _ => R) (S := fun _ => S) (A := 1) (B := 1) (d := ε)
      (fun _ => hf) (fun _ => hg) (fun _ => hn) (fun _ => hq.le)
      (fun _ => (one_mul ε).symm ▸ hδ) (fun _ => hR) (fun _ => (one_mul ε).symm ▸ hr)
    simpa [mixR] using h
  exact (conjugate_change hZ hY huZ huY hZ₁ hZ₂ hY₁ hY₂ (hf.smul_const R)
    (hg.smul_const S) hd hi hB he).trans_eq (by ring)

end Glass
