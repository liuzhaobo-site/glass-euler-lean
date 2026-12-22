import Paper.Sections.GeneratorBound
import Paper.Sections.Blend
import Mathlib.Analysis.Calculus.Deriv.Pi

/-! §7.2. The contribution of an acoustic group to the spatial field
and its mass columns before conjugation. Shapes and blend weights remain
fixed during differentiation. The estimates are pointwise in space. -/
noncomputable section
open Set
open scoped Matrix.Norms.Operator
namespace Glass
set_option backward.isDefEq.respectTransparency false

variable {γ ε K M : ℝ} {ι : Type*} [Fintype ι]

def blendField (γ ε : ℝ) (p : ι → ι → ℝ) (φ : ι → ℝ → ℝ) (m : ι → ℝ)
    (x : ℝ) : GasMatrix :=
  ∑ i, (m i * φ i x) • shockField γ ε (blendMass p m i)

def blendColumn (γ ε : ℝ) (p : ι → ι → ℝ) (φ : ι → ℝ → ℝ) (m : ι → ℝ)
    (l : ι) (x : ℝ) : GasMatrix :=
  φ l x • shockField γ ε (blendMass p m l) +
    ∑ i, (m i * φ i x * p i l) • deriv (shockField γ ε) (blendMass p m i)

/-- The smooth extension gives a two-sided derivative even at zero mass. -/
theorem blendField_partial [DecidableEq ι] (hg : 1 < γ) (ε : ℝ) (p : ι → ι → ℝ)
    (φ : ι → ℝ → ℝ) (m : ι → ℝ) (l : ι) (x : ℝ) :
    HasDerivAt (fun t => blendField γ ε p φ (Function.update m l t) x)
      (blendColumn γ ε p φ m l x) (m l) := by
  have hf := (shockField_smooth hg ε).differentiable (by simp)
  have hu := hasDerivAt_pi.mp (hasDerivAt_update m l (m l))
  have hd (i : ι) := ((hu i).mul_const (φ i x)).smul
    ((hf _).hasDerivAt.scomp (m l) (blendMass_partial p m l i))
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)
  unfold blendField blendColumn
  rw [add_comm]
  simpa only [Pi.smul_apply,Function.comp_apply,Function.update_eq_self,Finset.sum_add_distrib,
    smul_smul,Pi.single_apply,ite_mul,one_mul,zero_mul,ite_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] using! hs

variable {p : ι → ι → ℝ} {m : ι → ℝ}

/-- M may be any upper bound for the total mass, up to one.
No sign, smoothness or normalization of the shapes is needed here. -/
theorem blendColumn_bound (hg : 1 < γ) (hK : 0 ≤ K)
    (hd : ∀ y ∈ Icc (0:ℝ) 1, ‖deriv (shockField γ ε) y‖ ≤ K*y)
    (hp : ∀ i j, p i j ∈ Icc (0:ℝ) 1) (hm : ∀ i, 0 ≤ m i)
    (ht : ∑ i, m i ≤ M) (hM : M ≤ 1) (φ : ι → ℝ → ℝ) (l : ι) (x : ℝ) :
    ‖blendColumn γ ε p φ m l x - φ l x • shockField γ ε 0‖ ≤
      K*M^2*|φ l x| + K*M*(∑ i, m i * |φ i x|) := by
  have h₀ : 0 ≤ M := (Finset.sum_nonneg (fun i _ => hm i)).trans ht
  have hi (i : ι) : blendMass p m i ∈ Icc 0 M :=
    ⟨(blendMass_bounds hp hm i).1, (blendMass_bounds hp hm i).2.trans ht⟩
  rw [blendColumn,add_sub_right_comm,← smul_sub]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have h := shockField_gap hg hK hd hM (hi l) (left_mem_Icc.mpr h₀)
    rw [sub_zero,abs_of_nonneg (hi l).1] at h
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ |φ l x| * (K*M*M) := mul_le_mul_of_nonneg_left
        (h.trans (mul_le_mul_of_nonneg_left (hi l).2 (mul_nonneg hK h₀))) (abs_nonneg _)
      _ = _ := by ring
  · rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (hm i),
      abs_of_nonneg (hp i l).1,mul_comm (K*M)]
    exact mul_le_mul (mul_le_of_le_one_right (mul_nonneg (hm i) (abs_nonneg _)) (hp i l).2)
      ((hd _ ⟨(hi i).1,(hi i).2.trans hM⟩).trans (mul_le_mul_of_nonneg_left (hi i).2 hK))
      (norm_nonneg _) (mul_nonneg (hm i) (abs_nonneg _))

theorem blendField_deriv_bound [DecidableEq ι] (hg : 1 < γ) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, ε = -1 ∨ ε = 1 →
      ∀ (p : ι → ι → ℝ) (m : ι → ℝ) (M : ℝ),
      (∀ i j, p i j ∈ Icc (0:ℝ) 1) → (∀ i, 0 ≤ m i) →
      ∑ i, m i ≤ M → M ≤ 1 → ∀ (φ : ι → ℝ → ℝ) (l : ι) (x : ℝ),
      ‖deriv (fun t => blendField γ ε p φ (Function.update m l t) x) (m l)
        - φ l x • shockField γ ε 0‖ ≤
          K*M^2*|φ l x| + K*M*(∑ i, m i * |φ i x|) := by
  obtain ⟨C,hC,h,_⟩ := generator_bound hg
  refine ⟨C,hC,fun ε he p m M hp hm ht hM φ l x => ?_⟩
  rw [(blendField_partial hg ε p φ m l x).deriv]
  exact blendColumn_bound hg hC.le (fun y hy => (h ε he y hy).2) hp hm ht hM φ l x

end Glass
