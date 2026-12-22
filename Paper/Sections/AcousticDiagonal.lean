import Paper.Sections.MassDifferential
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! §7.2. Diagonal entries of the actual mass partial, before conjugation.
The normalization refers to translated kernels on the full line. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
set_option backward.isDefEq.respectTransparency false

variable {γ : ℝ}

private def evalDiag (k : Fin 3) : GasMatrix →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A k k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem shockField_diag_deriv (hg : 1 < γ) (ε y : ℝ) :
    deriv (shockField γ ε) y 0 0 = beta γ * deriv (shockFieldS γ ε) y ∧
    deriv (shockField γ ε) y 2 2 = deriv (shockFieldS γ ε) y := by
  have hd := ((shockField_smooth hg ε).differentiable (by simp) y).hasDerivAt
  have hs := ((shockFieldS_smooth hg ε).differentiable (by simp) y).hasDerivAt
  have h₀ : HasDerivAt (fun t => alpha γ * (-ε) + beta γ * shockFieldS γ ε t)
      (deriv (shockField γ ε) y 0 0) y :=
    (evalDiag 0).hasFDerivAt.comp_hasDerivAt y hd
  have h₂ : HasDerivAt (shockFieldS γ ε) (deriv (shockField γ ε) y 2 2) y :=
    (evalDiag 2).hasFDerivAt.comp_hasDerivAt y hd
  exact ⟨h₀.unique ((hs.const_mul (beta γ)).const_add (alpha γ * (-ε))),h₂.unique hs⟩

variable {ι : Type*} [Fintype ι] (p : ι → ι → ℝ) (φ : ι → ℝ → ℝ) (m : ι → ℝ) (l : ι)

theorem blendColumn_diag (γ ε : ℝ)
    (hi : ∀ i, Integrable (φ i)) (hu : ∀ i, ∫ x, φ i x = 1) (k : Fin 3) :
    Integrable (fun x => blendColumn γ ε p φ m l x k k) ∧
    (∫ x, blendColumn γ ε p φ m l x k k) =
      shockField γ ε (blendMass p m l) k k +
        ∑ i, m i * (deriv (shockField γ ε) (blendMass p m i) k k * p i l) := by
  simp only [blendColumn,Matrix.add_apply,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  have ha := (hi l).mul_const (shockField γ ε (blendMass p m l) k k)
  have hb (i : ι) (_ : i ∈ Finset.univ) :=
    (((hi i).const_mul (m i)).mul_const (p i l)).mul_const
      (deriv (shockField γ ε) (blendMass p m i) k k)
  have hc := integrable_finsetSum _ hb
  refine ⟨ha.add hc,?_⟩
  rw [integral_add ha hc,integral_finsetSum _ hb]
  simp_rw [integral_mul_const, integral_const_mul, hu, one_mul, mul_one]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ring)

variable [DecidableEq ι]

theorem acoustic_diagonal (hg : 1 < γ) (ε : ℝ) (p : ι → ι → ℝ) (φ : ι → ℝ → ℝ)
    (m : ι → ℝ) (l : ι) (hi : ∀ i, Integrable (φ i)) (hu : ∀ i, ∫ x, φ i x = 1) :
    let D := fun x => deriv (fun t => blendField γ ε p φ (Function.update m l t) x) (m l)
    Integrable D ∧ (∀ k : Fin 3, Integrable (fun x => D x k k)) ∧
    (∫ x, D x 0 0) = alpha γ * (-ε) + beta γ * (∫ x, D x 2 2) ∧
    (∫ x, D x 2 2) = shockFieldS γ ε (blendMass p m l) +
      ∑ i, m i * (deriv (shockFieldS γ ε) (blendMass p m i) * p i l) := by
  dsimp only
  simp_rw [fun x => (blendField_partial hg ε p φ m l x).deriv]
  have hh := blendColumn_diag p φ m l γ ε hi hu
  have h₂ := (hh 2).2
  simp_rw [fun y => (shockField_diag_deriv hg ε y).2] at h₂
  refine ⟨?_,fun k => (hh k).1,?_,h₂⟩
  · exact ((hi l).smul_const _).add (integrable_finsetSum _
      (fun i _ => (((hi i).const_mul (m i)).mul_const (p i l)).smul_const _))
  · rw [(hh 0).2,h₂]
    simp_rw [fun y => (shockField_diag_deriv hg ε y).1]
    change alpha γ * (-ε) + beta γ * shockFieldS γ ε (blendMass p m l) + _ =
      alpha γ * (-ε) + beta γ * (shockFieldS γ ε (blendMass p m l) + _)
    rw [mul_add (beta γ),Finset.mul_sum,←add_assoc]
    exact congrArg (_ + ·) (Finset.sum_congr rfl (fun _ _ => by ring))

theorem acoustic_diagonal_a (hg : 1 < γ) (p : ι → ι → ℝ) (φ : ι → ℝ → ℝ)
    (m : ι → ℝ) (l : ι) (hi : ∀ i, Integrable (φ i)) (hu : ∀ i, ∫ x, φ i x = 1)
    (hp : ∀ i j, p i j ∈ Icc (0:ℝ) 1) (hm : ∀ i, 0 ≤ m i)
    (hM : ∑ i, m i ≤ 1/2) :
    let D := fun x => deriv (fun t => blendField γ (-1) p φ (Function.update m l t) x) (m l)
    (∫ x, D x 2 2) ∈ Icc 0 (4 * shockCoeff γ * (∑ i, m i)^2) := by
  dsimp only
  rw [(acoustic_diagonal hg (-1) p φ m l hi hu).2.2.2]
  exact blendColumnS_bounds hg hp hm hM l

theorem acoustic_diagonal_d_isolated (hg : 1 < γ) (p : ι → ι → ℝ) (φ : ι → ℝ → ℝ)
    (m : ι → ℝ) (l : ι) (hi : ∀ i, Integrable (φ i)) (hu : ∀ i, ∫ x, φ i x = 1)
    (hr : ∀ i, p l i = if l = i then 1 else 0)
    (hc : ∀ i, p i l = if i = l then 1 else 0) :
    let D := fun x => deriv (fun t => blendField γ 1 p φ (Function.update m l t) x) (m l)
    (∫ x, D x 2 2) = -deriv (jump γ) (m l) := by
  dsimp only
  have hmass : blendMass p m l = m l := by simp [blendMass,hr,ite_mul]
  rw [(acoustic_diagonal hg 1 p φ m l hi hu).2.2.2]
  simp only [hc,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hmass]
  have h := ((hasDerivAt_id' (m l)).mul
    ((shockFieldS_smooth hg 1).differentiable (by simp) (m l)).hasDerivAt).unique
    (fieldS_mass_deriv hg 1 (m l))
  simpa using h

theorem acoustic_diagonal_d (hg : 1 < γ) (p : ι → ι → ℝ) (φ : ι → ℝ → ℝ)
    (m : ι → ℝ) (l : ι) (hi : ∀ i, Integrable (φ i)) (hu : ∀ i, ∫ x, φ i x = 1)
    (hp : ∀ i j, p i j = if i = j then 1 else 0) :
    let D := fun x => deriv (fun t => blendField γ 1 p φ (Function.update m l t) x) (m l)
    (∫ x, D x 2 2) = -deriv (jump γ) (m l) :=
  acoustic_diagonal_d_isolated hg p φ m l hi hu (hp l) (fun i => hp i l)

end Glass
