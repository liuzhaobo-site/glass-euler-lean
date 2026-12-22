import Next.SlicePairs
import Paper.Sections.CutAverage

/-! §7.2. Separate the variation in the density from the variation
of the shock generators in a principal mass column. -/
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ M : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {Z : ℝ → GasMatrix}

theorem principalColumn_expand_of_integrable (hg : 1 < γ) (ε : ℝ)
    (p : ι → ι → ℝ) (m : ι → ℝ) (φ : ι → ℝ → ℝ) (l : ι)
    (hint : ∀ i (D : GasMatrix), Integrable (fun x => Z x * (φ i x • D) * (Z x)⁻¹)) :
    principalColumn γ ε Z p m φ l =
      ordinaryColumn Z (φ l) (shockField γ ε (blendMass p m l)) +
        ∑ i, (m i * p i l) • ordinaryColumn Z (φ i)
          (deriv (shockField γ ε) (blendMass p m i)) := by
  let D := fun i => deriv (shockField γ ε) (blendMass p m i)
  let f := fun i x => Z x * (φ i x • D i) * (Z x)⁻¹
  have he (i : ι) (x : ℝ) :
      Z x * ((m i * φ i x * p i l) • D i) * (Z x)⁻¹ = (m i * p i l) • f i x := by
    rw [mul_right_comm,mul_smul,mul_smul_comm,smul_mul_assoc]
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun x => (m i * p i l) • f i x) := (hint i (D i)).smul (m i * p i l)
  let R := shockField γ ε (blendMass p m l)
  calc
    _ = ∫ x, Z x * (φ l x • R) * (Z x)⁻¹ + ∑ i, (m i * p i l) • f i x := by
      unfold principalColumn
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [(blendField_partial hg ε p φ m l x).deriv,blendColumn,
        mul_add,add_mul,Finset.mul_sum,Finset.sum_mul]
      exact congrArg (Z x * (φ l x • R) * (Z x)⁻¹ + ·)
        (Finset.sum_congr rfl fun i _ => he i x)
    _ = (∫ x, Z x * (φ l x • R) * (Z x)⁻¹) + ∑ i, ∫ x, (m i * p i l) • f i x := by
      rw [integral_add (hint l R) (integrable_finsetSum _ hi),integral_finsetSum _ hi]
    _ = _ := congrArg (ordinaryColumn Z (φ l) R + ·)
      (Finset.sum_congr rfl fun i _ => integral_smul (m i * p i l) (f i))

theorem principalColumn_expand (hg : 1 < γ) (ε : ℝ) (p : ι → ι → ℝ)
    (m : ι → ℝ) (φ : ι → ℝ → ℝ) (l : ι)
    (hi : ∀ i, Integrable (φ i)) (hn : ∀ i x, 0 ≤ φ i x)
    (hc : Continuous Z) (hu : ∀ x, IsUnit (Z x))
    (hz : ∀ x, ‖Z x‖ ≤ M) (hz' : ∀ x, ‖(Z x)⁻¹‖ ≤ M) :
    principalColumn γ ε Z p m φ l =
      ordinaryColumn Z (φ l) (shockField γ ε (blendMass p m l)) +
        ∑ i, (m i * p i l) • ordinaryColumn Z (φ i)
          (deriv (shockField γ ε) (blendMass p m i)) := by
  refine principalColumn_expand_of_integrable hg ε p m φ l ?_
  intro i D
  simp only [mul_smul_comm,smul_mul_assoc]
  exact cut_average_integrable hn hi hc hu ((norm_nonneg _).trans (hz 0)) hz hz' i D

end Glass
