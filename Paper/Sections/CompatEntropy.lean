import Paper.Sections.TrialSystem
import Paper.Sections.Compatibility
import Paper.Sections.Blend

/-! §9. Entropy at a differentiability point in reverse time.
The paper's (3,3) entry is indexed by (2,2) in Lean. -/
open Set Filter Real
open scoped Matrix.Norms.Operator Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ : ℝ} {ι : Type*} [Fintype ι]

theorem entropy_velocity_nonneg (hg : 1 < γ) {σ c m : ℝ}
    (hc : 0 ≤ σ*c) (hm : m ∈ Icc (0:ℝ) (1/2)) :
    0 ≤ c * shockField γ (-σ) m 2 2 := by
  have he : shockField γ (-σ) m 2 2 = σ * shockFieldS γ (-1) m := by
    change shockFieldS γ (-σ) m = _
    simp [shockFieldS]
  rw [he,← mul_assoc,mul_comm c σ]
  exact mul_nonneg hc (a_field_bounds hg hm).1.1

theorem mixPhi_entropy_nonneg (hg : 1 < γ) (q c : ι → ℝ) (R : ι → GasMatrix)
    (hq : ∀ i, 0 ≤ q i)
    (hlabel : ∀ i, c i = 0 ∨ ∃ σ : ℝ, (σ = -1 ∨ σ = 1) ∧ 0 ≤ σ*c i ∧
      ∃ m ∈ Icc (0:ℝ) (1/2), R i = shockField γ (-σ) m) :
    0 ≤ mixPhi q c R 2 2 := by
  simp only [mixPhi,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine Finset.sum_nonneg fun i _ => ?_
  rcases hlabel i with h|⟨σ,_,hc,m,hm,h⟩
  · simp [h]
  rw [h,mul_comm (c i),mul_assoc]
  exact mul_nonneg (hq i) (entropy_velocity_nonneg hg hc hm)

variable {U : Path} {Z Φ : ℝ → ℝ → GasMatrix} {s x : ℝ}

theorem compat_entropy_hasDerivAt (Φ : ℝ → ℝ → GasMatrix)
    (hz : ∀ᶠ t in 𝓝 s, Z t x = stateMatrix γ (U t x))
    (hd : DifferentiableAt ℝ (fun t => Z t x) s) :
    HasDerivAt (fun t => entropy γ (U t x))
      (compatError Z Φ s x 2 2 - Φ s x 2 2) s := by
  have he := hz.self_of_nhds
  have hu : IsUnit (Z s x) := by rw [he]; exact gasMatrix_isUnit _ _ _ _
  have hpos : 0 < Z s x 2 2 := by rw [he]; exact exp_pos _
  have hprod : compatError Z Φ s x * Z s x = matrixTime Z s x + Z s x * Φ s x := by
    rw [compatError,mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      mul_one]
  have h₁ (M : GasMatrix) : (M * Z s x) 2 2 = M 2 2 * Z s x 2 2 := by
    rw [he]
    simp [stateMatrix,gasMatrix,triGroup,Matrix.mul_apply,Fin.sum_univ_succ]
  have h₂ (M : GasMatrix) : (Z s x * M) 2 2 = Z s x 2 2 * M 2 2 := by
    rw [he]
    simp [stateMatrix,gasMatrix,triGroup,Matrix.mul_apply,Fin.sum_univ_succ]
  have hh := congrArg (fun M : GasMatrix => M 2 2) hprod
  simp only [h₁,Matrix.add_apply,h₂] at hh
  have hv : matrixTime Z s x 2 2 / Z s x 2 2 = compatError Z Φ s x 2 2 - Φ s x 2 2 := by
    rw [div_eq_iff hpos.ne']
    linarith only [hh]
  have hentry : HasDerivAt (fun t => Z t x 2 2) (matrixTime Z s x 2 2) s :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hd.hasDerivAt 2) 2
  rw [← hv]
  apply (hentry.log hpos.ne').congr_of_eventuallyEq
  filter_upwards [hz] with t ht
  rw [ht]
  exact (log_exp _).symm

theorem compat_entropy (Φ : ℝ → ℝ → GasMatrix)
    (hz : ∀ t, Z t x = stateMatrix γ (U t x))
    (hd : DifferentiableAt ℝ (fun t => Z t x) s) :
    deriv (fun t => entropy γ (U t x)) s = compatError Z Φ s x 2 2 - Φ s x 2 2 :=
  (compat_entropy_hasDerivAt Φ (Eventually.of_forall hz) hd).deriv

theorem compat_entropy_le (hg : 1 < γ)
    (hz : ∀ᶠ t in 𝓝 s, Z t x = stateMatrix γ (U t x))
    (hd : DifferentiableAt ℝ (fun t => Z t x) s)
    (q c : ι → ℝ) (R : ι → GasMatrix) (hΦ : Φ s x = mixPhi q c R)
    (hq : ∀ i, 0 ≤ q i)
    (hlabel : ∀ i, c i = 0 ∨ ∃ σ : ℝ, (σ = -1 ∨ σ = 1) ∧ 0 ≤ σ*c i ∧
      ∃ m ∈ Icc (0:ℝ) (1/2), R i = shockField γ (-σ) m) :
    deriv (fun t => entropy γ (U t x)) s ≤ compatError Z Φ s x 2 2 ∧
    deriv (fun t => entropy γ (U t x)) s ≤ ‖compatError Z Φ s x‖ := by
  have h : 0 ≤ Φ s x 2 2 := by rw [hΦ]; exact mixPhi_entropy_nonneg hg q c R hq hlabel
  rw [(compat_entropy_hasDerivAt Φ hz hd).deriv]
  exact ⟨sub_le_self _ h, (sub_le_self _ h).trans
    ((le_abs_self _).trans (gasMatrix_entry_le _ _ _))⟩

end Glass
