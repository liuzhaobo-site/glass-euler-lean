import Paper.Sections.StationarySlice
import Paper.Sections.Charts
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! §8.2. Recover the physical state from its matrix and transfer the
matrix estimates to the norm of the conserved variables. -/
noncomputable section
open Real Metric
open scoped Matrix.Norms.Operator ContDiff Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ : ℝ} {p : State}

def stateMatrixInverse (γ : ℝ) (Z : GasMatrix) : State :=
  gasState γ ((log (Z 0 0) - beta γ * log (Z 2 2)) / alpha γ)
    (Z 0 1 / √γ) (log (Z 2 2))

theorem stateMatrixInverse_left (hg : 1 < γ) (hp : Physical γ p) :
    stateMatrixInverse γ (stateMatrix γ p) = p := by
  have hγ := (sqrt_pos.mpr (show 0 < γ by linarith)).ne'
  have ha := (alpha_bounds hg).1.ne'
  change gasState γ
    ((log (gasH γ (log (pressure γ p)) (entropy γ p)) -
      beta γ * log (exp (entropy γ p))) / alpha γ)
    (√γ*p 1 / √γ) (log (exp (entropy γ p))) = p
  rw [gasH,log_exp,log_exp,add_sub_cancel_right,mul_div_cancel_left₀ _ ha,
    mul_div_cancel_left₀ _ hγ, gasState_surj hg hp]

theorem stateMatrixInverse_smooth (γ : ℝ) {Z : GasMatrix}
    (hh : Z 0 0 ≠ 0) (hs : Z 2 2 ≠ 0) :
    ContDiffAt ℝ ∞ (stateMatrixInverse γ) Z := by
  have h (i j : Fin 3) : ContDiffAt ℝ ∞ (fun U : GasMatrix => U i j) Z := by
    let ev : GasMatrix →L[ℝ] ℝ :=
      { toFun := fun U => U i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := continuous_id.matrix_elem i j }
    exact ev.contDiff.contDiffAt
  let S := fun U : GasMatrix => log (U 2 2)
  let q := fun U : GasMatrix => (log (U 0 0) - beta γ * S U) / alpha γ
  let v := fun U : GasMatrix => U 0 1 / √γ
  have hS : ContDiffAt ℝ ∞ S Z := (h 2 2).log hs
  have hq : ContDiffAt ℝ ∞ q Z :=
    (((h 0 0).log hh).sub (contDiffAt_const.mul hS)).div_const _
  have hv : ContDiffAt ℝ ∞ v Z := (h 0 1).div_const _
  change ContDiffAt ℝ ∞ (conserved γ ∘ (fun U => triple (gasTau γ (q U) (S U))
    (v U) (exp (q U)))) Z
  apply (conserved_smooth γ).contDiffAt.comp Z
  apply (contDiffAt_piLp _).mpr
  intro i
  fin_cases i
  · exact ((hS.sub hq).div_const γ).exp
  · exact hv
  · exact hq.exp

/-- Physicality of the two compared states ensures exact inversion. At
the reference point, positivity of both exponential entries is automatic. -/
theorem state_matrix_inverse_lip (hg : 1 < γ) {p : State} (_hp : Physical γ p) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ u v : State, Physical γ u → Physical γ v →
      ‖stateMatrix γ u-stateMatrix γ p‖ ≤ r → ‖stateMatrix γ v-stateMatrix γ p‖ ≤ r →
      ‖u-v‖ ≤ K * ‖stateMatrix γ u-stateMatrix γ v‖ := by
  have hh : stateMatrix γ p 0 0 ≠ 0 :=
    (exp_pos (alpha γ * log (pressure γ p) + beta γ * entropy γ p)).ne'
  have hs : stateMatrix γ p 2 2 ≠ 0 := (exp_pos (entropy γ p)).ne'
  have hd : ContDiffAt ℝ 1 (stateMatrixInverse γ) (stateMatrix γ p) :=
    (stateMatrixInverse_smooth γ hh hs).of_le (by decide)
  obtain ⟨K,U,hU,hK⟩ := hd.exists_lipschitzOnWith
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp hU
  refine ⟨r,(K:ℝ)+1,hr,by positivity,?_⟩
  intro u v hu hv h₁ h₂
  have hl := hK.norm_sub_le
    (hr' (show stateMatrix γ u ∈ closedBall (stateMatrix γ p) r by
      rwa [mem_closedBall,dist_eq_norm]))
    (hr' (show stateMatrix γ v ∈ closedBall (stateMatrix γ p) r by
      rwa [mem_closedBall,dist_eq_norm]))
  rw [stateMatrixInverse_left hg hu, stateMatrixInverse_left hg hv] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (norm_nonneg _))

end Glass
