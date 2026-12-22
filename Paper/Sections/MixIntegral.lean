import Paper.Sections.GeneratorBound
import Paper.Sections.Mixing
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Set MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] {γ K V : ℝ}

def LabelField (γ : ℝ) (R : GasMatrix) : Prop :=
  R = gasGenerator γ 0 (-1) 0 ∨
    ∃ ε : ℝ, (ε = -1 ∨ ε = 1) ∧ ∃ m ∈ Icc (0:ℝ) 1, R = shockField γ ε m

theorem label_bounds (hg : 1 < γ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R, LabelField γ R →
      ‖R‖ ≤ K ∧ ∃ r t s, R = triLie r t s := by
  obtain ⟨K,hk,ha,hc⟩ := generator_bound hg
  refine ⟨K,hk,fun R hr => ?_⟩
  rcases hr with rfl|⟨ε,he,m,hm,rfl⟩
  · exact ⟨hc,_,_,_,rfl⟩
  · exact ⟨(ha ε he m hm).1,_,_,_,rfl⟩

theorem mix_integral (q : ι → ℝ → ℝ) (R : ι → GasMatrix)
    (hm : ∀ i x, 0 ≤ q i x) (hi : ∀ i, Integrable (q i))
    (hK : 0 < K) (hb : ∀ i, ‖R i‖ ≤ K)
    (hv : (∑ i, ∫ x, q i x) ≤ 2 * V) :
    Integrable (fun x => mixR (fun i => q i x) R) ∧
    (∫ x, ‖mixR (fun i => q i x) R‖) ≤ 2 * K * V := by
  have h : Integrable (fun x => mixR (fun i => q i x) R) := by
    unfold mixR
    exact integrable_finsetSum _ (fun i _ => (hi i).smul_const (R i))
  refine ⟨h,?_⟩
  calc
    _ ≤ ∫ x, ∑ i, K * q i x := by
      apply integral_mono h.norm (integrable_finsetSum _ (fun i _ => (hi i).const_mul _))
      intro x
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul,Real.norm_of_nonneg (hm i x),mul_comm]
      exact mul_le_mul_of_nonneg_right (hb i) (hm i x)
    _ = K * (∑ i, ∫ x, q i x) := by
      rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _),Finset.mul_sum]
      simp_rw [integral_const_mul]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hv hK.le]

theorem mix_triangular (q : ι → ℝ → ℝ) (R : ι → GasMatrix)
    (hc : ∀ i, Continuous (q i)) (hr : ∀ i, ∃ r t s, R i = triLie r t s) :
    ∃ r t s : ℝ → ℝ, Continuous r ∧ Continuous t ∧ Continuous s ∧
      (∀ x, mixR (fun i => q i x) R = triLie (r x) (t x) (s x)) := by
  choose r t s h using hr
  let f := fun (u : ι → ℝ) (x : ℝ) => ∑ i, q i x * u i
  have hf (u) : Continuous (f u) := continuous_finsetSum _ (fun i _ => (hc i).mul continuous_const)
  refine ⟨f r,f t,f s,hf _,hf _,hf _,?_⟩
  intro x
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [mixR,Matrix.sum_apply,h,triLie,f]

end Glass
