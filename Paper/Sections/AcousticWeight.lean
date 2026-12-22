import Paper.Sections.Blend
import Paper.Sections.Inverse
import Paper.Sections.MixIntegral

/-! Comparison in the logarithmic sound speed coordinate. The signed
same-family contribution dominates one half per unit mass. This suffices
for separation without using an asymptotic inequality at zero. -/
noncomputable section
open Set MeasureTheory
namespace Glass
variable {γ x V : ℝ}

def acousticWeight (γ x : ℝ) := (1-alpha γ) - beta γ * shockFieldS γ (-1) x

theorem acoustic_weight (hg : 1 < γ) (hx : x ∈ Icc (0:ℝ) (2*V)) (hs : 2*V ≤ 1/2) :
    acousticWeight γ x ∈ Icc (1/2:ℝ) 1 ∧
    |acousticWeight γ x - (1-alpha γ)| ≤ 8 * beta γ * shockCoeff γ * V^2 := by
  obtain ⟨ha,ha'⟩ := alpha_bounds hg
  have hb := beta_pos hg
  have hc := shockCoeff_pos hg
  obtain ⟨h₁,h₂⟩ := (a_field_bounds hg (show x ∈ Icc (0:ℝ) (1/2) from
    ⟨hx.1,hx.2.trans hs⟩)).1
  have h₃ : shockCoeff γ ≤ 1 := by unfold shockCoeff; nlinarith
  have h₄ : shockFieldS γ (-1) x ≤ 1 := by
    have hx' : x^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ hx.1 (hx.2.trans hs) 2
    nlinarith [mul_le_mul_of_nonneg_right h₃ (sq_nonneg x)]
  unfold acousticWeight
  constructor
  · constructor
    · linarith [alpha_add_beta hg,mul_le_mul_of_nonneg_left h₄ hb.le]
    · linarith [mul_nonneg hb.le h₁]
  · rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg hb.le h₁)]
    have he := h₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 2)
      (by positivity))
    exact (mul_le_mul_of_nonneg_left he hb.le).trans_eq (by ring)

theorem acoustic_intervening (hg : 1 < γ) {ι : Type*} [Fintype ι]
    {m : ι → ℝ} {q : ι → ℝ → ℝ} {J : Set ℝ}
    (hm : ∀ i, m i ∈ Icc (0:ℝ) (2*V)) (hs : 2*V ≤ 1/2)
    (hi : ∀ i, Integrable (q i)) (hn : ∀ i x, 0 ≤ q i x) :
    let M := ∑ i, ∫ x in J, q i x
    let D := ∫ x in J, ∑ i, q i x * acousticWeight γ (m i)
    M/2 ≤ D ∧ D ≤ M ∧ |D - (1-alpha γ)*M| ≤ 8*beta γ*shockCoeff γ*V^2*M := by
  intro M D
  have he : D = ∑ i, (∫ x in J, q i x) * acousticWeight γ (m i) := by
    unfold D
    rw [integral_finsetSum _ (fun i _ => ((hi i).mul_const _).integrableOn)]
    simp_rw [integral_mul_const]
  have hp (i) : 0 ≤ ∫ x in J, q i x := integral_nonneg (hn i)
  rw [he]
  unfold M
  refine ⟨?_,?_,?_⟩
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ =>
      (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (acoustic_weight hg (hm i) hs).1.1 (hp i))
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right (hp i) (acoustic_weight hg (hm i) hs).1.2
  · rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [mul_comm (1-alpha γ),← mul_sub,abs_mul,abs_of_nonneg (hp i),mul_comm]
    exact mul_le_mul_of_nonneg_right (acoustic_weight hg (hm i) hs).2 (hp i)

end Glass
