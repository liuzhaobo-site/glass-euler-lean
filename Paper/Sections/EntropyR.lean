import Paper.Sections.FluxIntegral
import Paper.Sections.ReconstructionBound

/-! §8.2. Spatial oscillation of the entropy. The stationary mass
budget enters separately from the quadratic acoustic coefficients. -/
open Set MeasureTheory Real
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] {γ V K : ℝ}

theorem mixR_entropy (hg : 1 < γ) (q : ι → ℝ → ℝ) (R : ι → GasMatrix)
    (hm : ∀ i x, 0 ≤ q i x) (hi : ∀ i, Integrable (q i))
    (hv : (∑ i, ∫ x, q i x) ≤ 2*V) (hs : 2*V ≤ 1/2)
    (hlabel : ∀ i, R i = gasGenerator γ 0 (-1) 0 ∨ ∃ ε : ℝ, (ε = -1 ∨ ε = 1) ∧
      ∃ m ∈ Icc (0:ℝ) (2*V), R i = shockField γ ε m)
    (hk : (∑ i, if R i = gasGenerator γ 0 (-1) 0 then ∫ x, q i x else 0) ≤ K*V^3) :
    Integrable (fun x => mixR (fun i => q i x) R 2 2) ∧
    (∫ x, |mixR (fun i => q i x) R 2 2|) ≤ (16*shockCoeff γ+K)*V^3 := by
  let B := 8*shockCoeff γ*V^2
  have hC := shockCoeff_pos hg
  have hB : 0 ≤ B := by unfold B; positivity
  have hb (i : ι) : (∫ x, q i x) * |R i 2 2| ≤ B * (∫ x, q i x) +
      (if R i = gasGenerator γ 0 (-1) 0 then ∫ x, q i x else 0) := by
    have hq : 0 ≤ ∫ x, q i x := integral_nonneg (fun x => hm i x)
    by_cases he : R i = gasGenerator γ 0 (-1) 0
    · rw [ite_eq_left he, he]
      simp [gasGenerator,triLie,mul_nonneg hB hq]
    obtain ⟨ε,hε,m,hmi,hr⟩ := (hlabel i).resolve_left he
    rw [ite_eq_right he,add_zero,hr,mul_comm]
    exact mul_le_mul_of_nonneg_right (acoustic_entropy_entry hg hε hmi hs) hq
  simp only [mixR,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  have hint := integrable_finsetSum Finset.univ (fun i _ => (hi i).mul_const (R i 2 2))
  have hi' (i : ι) := (hi i).mul_const |R i 2 2|
  refine ⟨hint,?_⟩
  calc
    _ ≤ ∫ x, ∑ i, q i x * |R i 2 2| := by
      apply integral_mono hint.abs (integrable_finsetSum _ (fun i _ => hi' i))
      intro x
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul,abs_of_nonneg (hm i x)]
    _ = ∑ i, (∫ x, q i x) * |R i 2 2| := by
      rw [integral_finsetSum _ (fun i _ => hi' i)]
      simp_rw [integral_mul_const]
    _ ≤ ∑ i, (B * (∫ x, q i x) +
        (if R i = gasGenerator γ 0 (-1) 0 then ∫ x, q i x else 0)) :=
      Finset.sum_le_sum (fun i _ => hb i)
    _ ≤ B * (2*V) + K*V^3 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hv hB) hk
    _ = _ := by unfold B; ring

theorem triangular_log_deriv {Z F : ℝ → GasMatrix} {x : ℝ}
    (htri : ∃ h t s, Z x = triGroup h t s) (hp : 0 < Z x 2 2)
    (hz : HasDerivAt Z (Z x * F x) x) :
    HasDerivAt (fun y => log (Z y 2 2)) (F x 2 2) x := by
  have hd : HasDerivAt (fun y => Z y 2 2) ((Z x * F x) 2 2) x :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hz 2) 2
  have he : (Z x * F x) 2 2 = Z x 2 2 * F x 2 2 := by
    obtain ⟨h,t,s,hZ⟩ := htri
    simp [hZ,triGroup,Matrix.mul_apply,Fin.sum_univ_succ]
  rw [he] at hd
  simpa only [mul_div_cancel_left₀ _ hp.ne'] using hd.log hp.ne'

theorem mixR_log_bound (hg : 1 < γ) (q : ι → ℝ → ℝ) (R : ι → GasMatrix)
    (hm : ∀ i x, 0 ≤ q i x) (hi : ∀ i, Integrable (q i))
    (hv : (∑ i, ∫ x, q i x) ≤ 2*V) (hs : 2*V ≤ 1/2)
    (hlabel : ∀ i, R i = gasGenerator γ 0 (-1) 0 ∨ ∃ ε : ℝ, (ε = -1 ∨ ε = 1) ∧
      ∃ m ∈ Icc (0:ℝ) (2*V), R i = shockField γ ε m)
    (hk : (∑ i, if R i = gasGenerator γ 0 (-1) 0 then ∫ x, q i x else 0) ≤ K*V^3)
    {Z : ℝ → GasMatrix} (htri : ∀ x, ∃ h t s, Z x = triGroup h t s)
    (hp : ∀ x, 0 < Z x 2 2)
    (hz : ∀ x, HasDerivAt Z (Z x * mixR (fun i => q i x) R) x) (x y : ℝ) :
    |log (Z x 2 2) - log (Z y 2 2)| ≤ (16*shockCoeff γ+K)*V^3 := by
  obtain ⟨hint,hb⟩ := mixR_entropy hg q R hm hi hv hs hlabel hk
  let F := fun t => mixR (fun i => q i t) R
  have hd (t : ℝ) := triangular_log_deriv (F := F) (htri t) (hp t) (hz t)
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := y) (b := x) (fun t _ => hd t) hint.intervalIntegrable
  rw [← hsub, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  exact (setIntegral_le_integral hint.norm
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)).trans hb

end Glass
