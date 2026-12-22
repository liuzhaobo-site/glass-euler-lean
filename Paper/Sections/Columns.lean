import Paper.Sections.Blend
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open Set MeasureTheory
namespace Glass

variable {ι : Type*} [Fintype ι]

/-- Fixed translated profiles. Each has unit integral on the whole line. -/
theorem integrate_partial (φ : ι → ℝ → ℝ) (hφ : ∀ i, Integrable (φ i))
    (hn : ∀ i, ∫ x, φ i x = 1) (f : ι → ℝ → ℝ) (m : ℝ)
    (hd : ∀ i, DifferentiableAt ℝ (f i) m) :
    (∫ x, deriv (fun t => ∑ i, f i t * φ i x) m) =
      deriv (fun t => ∑ i, f i t) m := by
  have h (x : ℝ) :
      deriv (fun t => ∑ i, f i t * φ i x) m = ∑ i, deriv (f i) m * φ i x := by
    exact (HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => (hd i).hasDerivAt.mul_const (φ i x))).deriv
  simp_rw [h]
  rw [integral_finsetSum _ (fun i _ => (hφ i).const_mul _),deriv_fun_sum (fun i _ => hd i)]
  simp [integral_const_mul,hn]

theorem integrated_a_column [DecidableEq ι] {γ : ℝ} (hg : 1 < γ)
    (φ : ι → ℝ → ℝ) (hφ : ∀ i, Integrable (φ i)) (hn : ∀ i, ∫ x, φ i x = 1)
    {p : ι → ι → ℝ} {m : ι → ℝ} (hp : ∀ i j, p i j ∈ Icc (0:ℝ) 1)
    (hm : ∀ i, 0 ≤ m i) (hM : ∑ i, m i ≤ 1/2) (l : ι) :
    (∫ x, deriv (fun t => ∑ i, Function.update m l t i *
      shockFieldS γ (-1) (blendMass p (Function.update m l t) i) * φ i x) (m l)) ∈
      Icc 0 (4 * shockCoeff γ * (∑ i, m i)^2) := by
  let f := fun i t => Function.update m l t i *
    shockFieldS γ (-1) (blendMass p (Function.update m l t) i)
  have hd (i : ι) : DifferentiableAt ℝ (f i) (m l) := by
    have he : DifferentiableAt ℝ (fun t => Function.update m l t i) (m l) := by
      by_cases hi : i = l
      · subst i
        simp only [Function.update_self]
        exact (hasDerivAt_id' (m l)).differentiableAt
      · simp only [Function.update_of_ne hi]
        exact differentiableAt_const _
    have hh := (shockFieldS_smooth hg (-1)).differentiable (by simp)
    exact he.mul ((hh _).comp _ (blendMass_partial p m l i).differentiableAt)
  change (∫ x, deriv (fun t => ∑ i, f i t * φ i x) (m l)) ∈ _
  rw [integrate_partial φ hφ hn f (m l) hd]
  exact blendEntropy_deriv_bounds hg hp hm hM l

end Glass
