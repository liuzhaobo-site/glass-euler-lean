import Paper.Sections.MassDifferential
import Paper.Sections.ConjugateColumn

open Set Filter MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
set_option backward.isDefEq.respectTransparency false

variable {γ ε M K : ℝ} {ι : Type*} [Fintype ι]
    {p : ι → ι → ℝ} {m : ι → ℝ} {φ : ι → ℝ → ℝ}

theorem column_integral_bound (hg : 1 < γ) (hK : 0 ≤ K)
    (hd : ∀ y ∈ Icc (0:ℝ) 1, ‖deriv (shockField γ ε) y‖ ≤ K*y)
    (hp : ∀ i j, p i j ∈ Icc (0:ℝ) 1) (hm : ∀ i, 0 ≤ m i)
    (ht : ∑ i, m i ≤ M) (hM : M ≤ 1) (l : ι)
    (hi : ∀ i, Integrable (φ i)) (hn : ∀ i x, 0 ≤ φ i x) (hu : ∀ i, ∫ x, φ i x = 1) :
    Integrable (blendColumn γ ε p φ m l) ∧
    (∫ x, ‖blendColumn γ ε p φ m l x - φ l x • shockField γ ε 0‖) ≤ 2*K*M^2 := by
  have hI : Integrable (blendColumn γ ε p φ m l) :=
    ((hi l).smul_const _).add (integrable_finsetSum _
      (fun i _ => (((hi i).const_mul (m i)).mul_const (p i l)).smul_const _))
  have hM' := (Finset.sum_nonneg (s := Finset.univ) (fun i _ => hm i)).trans ht
  refine ⟨hI,?_⟩
  have hj : Integrable (fun x => ∑ i, m i * φ i x) :=
    integrable_finsetSum _ (fun i _ => (hi i).const_mul _)
  calc
    _ ≤ ∫ x, K*M^2*φ l x + K*M*(∑ i, m i * φ i x) := by
      apply integral_mono (hI.sub ((hi l).smul_const _)).norm
        (((hi l).const_mul _).add (hj.const_mul _))
      intro x
      simpa only [abs_of_nonneg (hn _ _)] using!
        blendColumn_bound hg hK hd hp hm ht hM φ l x
    _ ≤ _ := by
      rw [integral_add ((hi l).const_mul _) (hj.const_mul _),integral_const_mul,
        integral_const_mul,hu,integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
      simp_rw [integral_const_mul,hu,mul_one]
      linarith [mul_le_mul_of_nonneg_left ht (mul_nonneg hK hM')]

end Glass
