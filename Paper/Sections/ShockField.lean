import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Paper.Sections.FieldIdentity
import Paper.Sections.FieldSmooth
import Paper.Sections.TriExp
import Paper.Sections.Relative

/-! §7, (7.1). The logarithm is characterized by its exponential in the real
triangular Lie algebra given in the paper. It is unique there globally. -/
noncomputable section
open Real Set
open scoped ContDiff
namespace Glass
variable {γ ε : ℝ}

def fieldCoords (γ ε m : ℝ) : State :=
  triple (-ε) (shockFieldS γ ε m) (shockFieldV γ ε m)

theorem field_zero (hg : 1 < γ) (ε : ℝ) :
    fieldCoords γ ε 0 = triple (-ε) 0 (-1) := by
  rw [fieldCoords,(field_base hg ε).1,(field_base hg ε).2]

theorem field_coordinates (γ ε : ℝ) {m : ℝ} (hm : m ≠ 0) :
    fieldCoords γ ε m 0 = -ε ∧ fieldCoords γ ε m 1 = -ε*(jump γ m/m) := by
  refine ⟨rfl,?_⟩
  change shockFieldS γ ε m = _
  rw [← mul_div_assoc,← fieldS_mul,mul_div_cancel_left₀ _ hm]

theorem field_even (hg : 1 < γ) (ε m : ℝ) :
    fieldCoords γ ε (-m) = fieldCoords γ ε m := by
  simp only [fieldCoords,fieldS_even hg,fieldV_even_of hg ε m (gasLogH_exp hg)]

theorem field_smooth (hg : 1 < γ) (ε : ℝ) : ContDiff ℝ ∞ (fieldCoords γ ε) := by
  apply (contDiff_piLp _).mpr
  intro i
  fin_cases i
  · exact contDiff_const (c := -ε)
  · exact shockFieldS_smooth hg ε
  · exact shockFieldV_smooth hg ε

theorem field_rate (hg : 1 < γ) (ε : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m ∈ Icc (0:ℝ) 1, ‖deriv (fieldCoords γ ε) m‖ ≤ C*m := by
  let f := fieldCoords γ ε
  have he : ∀ x, f (-x) = f x := field_even hg ε
  have hf : ContDiff ℝ ∞ f := field_smooth hg ε
  have hd := hf.differentiable (by simp)
  have hz : deriv f 0 = 0 := by
    have ha := (hd (-0)).hasDerivAt.scomp 0 (hasDerivAt_id' (0:ℝ)).neg
    have he' : f ∘ (fun t => -t) = f := funext he
    simp only [he',neg_zero,neg_smul,one_smul] at ha
    have h : -deriv f 0 = deriv f 0 := ha.unique (hd 0).hasDerivAt
    have h₂ : (2:ℝ) • deriv f 0 = 0 := by
      rw [two_smul]
      exact (add_eq_zero_iff_neg_eq.mpr h)
    exact (smul_eq_zero.mp h₂).resolve_left (by norm_num)
  have h' := (contDiff_infty_iff_deriv.mp hf).2
  obtain ⟨M,hM⟩ := h'.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_Icc (0:ℝ) 1) isCompact_Icc
  refine ⟨M+1,by positivity,fun x hx => ?_⟩
  have h := hM.norm_sub_le hx (left_mem_Icc.mpr zero_le_one)
  rw [hz,sub_zero,sub_zero,Real.norm_of_nonneg hx.1] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hx.1)

theorem tri_scale (m r t s : ℝ) : m • triLie r t s = triLie (m*r) (m*t) (m*s) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triLie]

theorem field_exp (hg : 1 < γ) (he : ε = -1 ∨ ε = 1) (m : ℝ) :
    NormedSpace.exp (m • shockField γ ε m) = shockRelative γ ε m := by
  obtain ⟨hs,hr⟩ := field_exponents hg he m
  rw [shockField,gasGenerator,tri_scale,tri_exp,hs,hr,
    fieldV_mul γ he m (exprelG_pos _).ne']
  rfl

theorem field_log_unique (hg : 1 < γ) (he : ε = -1 ∨ ε = 1) (m r s t : ℝ) :
    NormedSpace.exp (gasGenerator γ r s t) = shockRelative γ ε m ↔
      gasGenerator γ r s t = m • shockField γ ε m := by
  rw [← field_exp hg he m,shockField,gasGenerator,gasGenerator,tri_scale]
  refine ⟨fun h => ?_,congrArg NormedSpace.exp⟩
  obtain ⟨h₁,h₂,h₃⟩ := tri_exp_inj h
  rw [h₁,h₂,h₃]


theorem shock_generator (hg : 1 < γ) (he : ε = -1 ∨ ε = 1) :
    ContDiff ℝ ∞ (fieldCoords γ ε) ∧
    (∀ m, fieldCoords γ ε (-m) = fieldCoords γ ε m) ∧
    fieldCoords γ ε 0 = triple (-ε) 0 (-1) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ m ∈ Icc (0:ℝ) 1, ‖deriv (fieldCoords γ ε) m‖ ≤ C*m) ∧
    (∀ m : ℝ, m ≠ 0 → fieldCoords γ ε m 0 = -ε ∧
      fieldCoords γ ε m 1 = -ε*(jump γ m/m)) ∧
    ∀ m : ℝ, shockRelative γ ε (-m) = (shockRelative γ ε m)⁻¹ ∧
      NormedSpace.exp (m • shockField γ ε m) = shockRelative γ ε m ∧
      (∀ r s t, NormedSpace.exp (gasGenerator γ r s t) = shockRelative γ ε m →
        gasGenerator γ r s t = m • shockField γ ε m) ∧
      ∀ q v S : ℝ, let b := -ε*m
        (gasMatrix γ q v S)⁻¹ *
          gasMatrix γ (q+b) (v + (exp (q+b)-exp q)/(ε * acousticC γ q S * chi γ b))
            (S+jump γ b) = shockRelative γ ε m := by
  have h : ε^2 = 1 := by rcases he with rfl | rfl <;> norm_num
  exact ⟨field_smooth hg ε,field_even hg ε,field_zero hg ε,field_rate hg ε,
    fun _ hm => field_coordinates γ ε hm,fun m =>
    ⟨shockRelative_neg hg ε m,field_exp hg he m,
      fun r s t => (field_log_unique hg he m r s t).mp,fun q v S => shock_relative hg h q v S m⟩⟩

end Glass
