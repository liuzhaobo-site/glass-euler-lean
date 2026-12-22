import Paper.Sections.MixIntegral
import Paper.Sections.Blend
import Paper.Sections.Compatibility

/-! §8.2. Bounds for the flux field and its entropy coordinate on
a time slice, uniform in the number of labels. -/
open Set MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] {γ K V : ℝ}

theorem mixPhi_integral (q : ι → ℝ → ℝ) (c : ι → ℝ) (R : ι → GasMatrix)
    (hc : ∀ i, Continuous (q i)) (hm : ∀ i x, 0 ≤ q i x) (hi : ∀ i, Integrable (q i))
    (hvel : ∀ i, |c i| ≤ 2) (hK : 0 < K) (hb : ∀ i, ‖R i‖ ≤ K)
    (hv : (∑ i, ∫ x, q i x) ≤ 2*V) :
    Continuous (fun x => mixPhi (fun i => q i x) c R) ∧
    Integrable (fun x => mixPhi (fun i => q i x) c R) ∧
    (∫ x, ‖mixPhi (fun i => q i x) c R‖) ≤ 4*K*V := by
  have he (x : ℝ) : mixPhi (fun i => q i x) c R =
      mixR (fun i => q i x) (fun i => c i • R i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul, mul_comm]
  have hcr (i : ι) : ‖c i • R i‖ ≤ 2*K := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hvel i) (hb i) (norm_nonneg _) (by norm_num)
  obtain ⟨hint,hb'⟩ := mix_integral q _ hm hi (by positivity : 0 < 2*K) hcr hv
  simp_rw [he]
  exact ⟨continuous_finsetSum _ (fun i _ => (hc i).smul continuous_const), hint,
    hb'.trans_eq (by ring)⟩

theorem acoustic_entropy_entry (hg : 1 < γ) {ε m : ℝ} (he : ε = -1 ∨ ε = 1)
    (hm : m ∈ Icc (0:ℝ) (2*V)) (hs : 2*V ≤ 1/2) :
    |shockField γ ε m 2 2| ≤ 8*shockCoeff γ*V^2 := by
  have ha := (a_field_bounds hg (show m ∈ Icc (0:ℝ) (1/2) from ⟨hm.1,hm.2.trans hs⟩)).1
  have h : |shockField γ ε m 2 2| = shockFieldS γ (-1) m := by
    change |shockFieldS γ ε m| = _
    rcases he with rfl|rfl
    · exact abs_of_nonneg ha.1
    · rw [show shockFieldS γ 1 m = -shockFieldS γ (-1) m by simp [shockFieldS],
        abs_neg, abs_of_nonneg ha.1]
  rw [h]
  have hsq := pow_le_pow_left₀ hm.1 hm.2 2
  exact (ha.2.trans (mul_le_mul_of_nonneg_left hsq
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (shockCoeff_pos hg).le))).trans_eq (by ring)

/-- A label with zero velocity contributes exactly zero, even when
its entropy coordinate has size one. -/
theorem mixPhi_entropy (hg : 1 < γ) (q : ι → ℝ → ℝ) (c : ι → ℝ) (R : ι → GasMatrix)
    (hm : ∀ i x, 0 ≤ q i x) (hi : ∀ i, Integrable (q i)) (hvel : ∀ i, |c i| ≤ 2)
    (hv : (∑ i, ∫ x, q i x) ≤ 2*V) (hs : 2*V ≤ 1/2)
    (hlabel : ∀ i, c i = 0 ∨ ∃ ε : ℝ, (ε = -1 ∨ ε = 1) ∧
      ∃ m ∈ Icc (0:ℝ) (2*V), R i = shockField γ ε m) :
    Integrable (fun x => mixPhi (fun i => q i x) c R 2 2) ∧
    (∫ x, |mixPhi (fun i => q i x) c R 2 2|) ≤ 32*shockCoeff γ*V^3 := by
  let B := 16*shockCoeff γ*V^2
  have hC := shockCoeff_pos hg
  have hB : 0 ≤ B := by unfold B; positivity
  have hcoeff (i : ι) : |c i * R i 2 2| ≤ B := by
    rcases hlabel i with h|⟨ε,he,m,hmi,hr⟩
    · simpa [h] using hB
    rw [hr,abs_mul]
    exact (mul_le_mul (hvel i) (acoustic_entropy_entry hg he hmi hs)
      (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by unfold B; ring)
  have he (x : ℝ) : mixPhi (fun i => q i x) c R 2 2 =
      ∑ i, (c i * R i 2 2) * q i x := by
    simp only [mixPhi,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl (fun _ _ => mul_right_comm _ _ _)
  simp_rw [he]
  have hint := integrable_finsetSum Finset.univ (fun i _ => (hi i).const_mul (c i * R i 2 2))
  refine ⟨hint,?_⟩
  calc
    _ ≤ ∫ x, ∑ i, B * q i x := by
      apply integral_mono hint.abs (integrable_finsetSum _ (fun i _ => (hi i).const_mul B))
      intro x
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul,abs_of_nonneg (hm i x)]
      exact mul_le_mul_of_nonneg_right (hcoeff i) (hm i x)
    _ = B * (∑ i, ∫ x, q i x) := by
      rw [integral_finsetSum _ (fun i _ => (hi i).const_mul B), Finset.mul_sum]
      simp_rw [integral_const_mul]
    _ ≤ B * (2*V) := mul_le_mul_of_nonneg_left hv hB
    _ = _ := by unfold B; ring

end Glass
