import Paper.Sections.FieldSmooth
import Paper.Sections.FieldIdentity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! §7, (7.2) and the entropy component of (7.4).
All blend coefficients are held fixed during a unit mass change. -/
noncomputable section
open Set
namespace Glass

variable {γ x : ℝ}

private theorem jump_deriv_strict (hg : 1 < γ) :
    StrictMonoOn (deriv (jump γ)) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun _ h => (differentiableAt_of_deriv_ne_zero
      (jump_second_pos hg (mem_Ioi.mp h)).ne').continuousAt.continuousWithinAt
  · rw [isOpen_Ioi.interior_eq]
    exact fun _ h => jump_second_pos hg (mem_Ioi.mp h)

theorem fieldS_mass_deriv (hg : 1 < γ) (ε x : ℝ) :
    HasDerivAt (fun t => t * shockFieldS γ ε t) (-ε * deriv (jump γ) x) x := by
  rw [show (fun t => t * shockFieldS γ ε t) = (fun t => -ε * jump γ t)
      from funext (fieldS_mul γ ε)]
  exact (jump_deriv hg x).differentiableAt.hasDerivAt.const_mul _

theorem principalD_entropy_deriv (hg : 1 < γ) (x : ℝ) :
    deriv (fun t => t * shockFieldS γ 1 t) x = -deriv (jump γ) x := by
  simpa using (fieldS_mass_deriv hg 1 x).deriv

theorem a_field_bounds (hg : 1 < γ) (hx : x ∈ Icc (0:ℝ) (1/2)) :
    shockFieldS γ (-1) x ∈ Icc 0 (2 * shockCoeff γ * x^2) ∧
    deriv (shockFieldS γ (-1)) x ∈ Icc 0 (2 * shockCoeff γ * x) := by
  rcases hx.1.eq_or_lt with h | h
  · subst x
    obtain ⟨C,_,hC⟩ := even_rate (shockFieldS_smooth hg (-1)) (fieldS_even hg (-1))
    have hd := hC 0 (left_mem_Icc.mpr zero_le_one)
    rw [mul_zero,abs_nonpos_iff] at hd
    simp [hd,(field_base hg (-1)).1]
  have hj : Differentiable ℝ (jump γ) := fun t => (jump_deriv hg t).differentiableAt
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope (jump γ) h hj.continuous.continuousOn
    hj.differentiableOn
  rw [jump_zero,sub_zero,sub_zero] at he
  have he' : shockFieldS γ (-1) x = deriv (jump γ) t := by
    rw [he,eq_div_iff h.ne',mul_comm,fieldS_mul,neg_neg,one_mul]
  have hl : 0 ≤ shockFieldS γ (-1) x := he'.symm ▸ (jump_deriv_pos hg ht.1.ne').le
  have hu : shockFieldS γ (-1) x ≤ deriv (jump γ) x :=
    he'.trans_le (jump_deriv_strict hg ht.1 h ht.2).le
  have hmax := (jump_deriv_bounds hg h.le hx.2).2
  have hd := ((hasDerivAt_id' x).mul
    ((shockFieldS_smooth hg (-1)).differentiable (by simp) x).hasDerivAt).unique
    (fieldS_mass_deriv hg (-1) x)
  simp only [one_mul,neg_neg] at hd
  refine ⟨⟨hl,hu.trans hmax⟩,?_,?_⟩
  · apply nonneg_of_mul_nonneg_right _ h
    linarith only [hu,hd]
  · apply le_of_mul_le_mul_left _ h
    linarith only [hl,hd,hmax]

variable {ι : Type*} [Fintype ι]

def blendMass (p : ι → ι → ℝ) (m : ι → ℝ) (i : ι) :=
  ∑ j, p i j * m j

def blendEntropy (γ : ℝ) (p : ι → ι → ℝ) (m : ι → ℝ) :=
  ∑ i, m i * shockFieldS γ (-1) (blendMass p m i)

def blendColumnS (γ : ℝ) (p : ι → ι → ℝ) (m : ι → ℝ) (l : ι) :=
  shockFieldS γ (-1) (blendMass p m l) +
    ∑ i, m i * (deriv (shockFieldS γ (-1)) (blendMass p m i) * p i l)

section Partial
variable [DecidableEq ι]

omit [Fintype ι] in
private theorem update_deriv (m : ι → ℝ) (l i : ι) :
    HasDerivAt (fun t => Function.update m l t i) (if i = l then 1 else 0) (m l) := by
  by_cases hi : i = l
  · subst i
    simpa only [Function.update_self,ite_true] using (hasDerivAt_id' (m l))
  · simpa only [Function.update_of_ne hi,ite_eq_right hi] using (hasDerivAt_const (m l) (m i))

theorem blendMass_partial (p : ι → ι → ℝ) (m : ι → ℝ) (l i : ι) :
    HasDerivAt (fun t => blendMass p (Function.update m l t) i) (p i l) (m l) := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (update_deriv m l j).const_mul (p i j))
  unfold blendMass
  simpa only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using hd

/-- The two-sided partial derivative uses the smooth continuation at zero,
so a vanishing mass is allowed. -/
theorem blendEntropy_partial (hg : 1 < γ) (p : ι → ι → ℝ) (m : ι → ℝ) (l : ι) :
    HasDerivAt (fun t => blendEntropy γ p (Function.update m l t))
      (blendColumnS γ p m l) (m l) := by
  have h := (shockFieldS_smooth hg (-1)).differentiable (by simp)
  have hd (i : ι) := (update_deriv m l i).mul
    ((h _).hasDerivAt.comp (m l) (blendMass_partial p m l i))
  have he := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)
  unfold blendEntropy blendColumnS
  simpa only [Pi.mul_apply,Function.comp_apply,Function.update_eq_self,Finset.sum_add_distrib,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using! he

end Partial

theorem blendMass_bounds {p : ι → ι → ℝ} {m : ι → ℝ}
    (hp : ∀ i j, p i j ∈ Icc (0:ℝ) 1) (hm : ∀ i, 0 ≤ m i) (i : ι) :
    blendMass p m i ∈ Icc 0 (∑ j, m j) :=
  ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (hp i j).1 (hm j)),
    Finset.sum_le_sum (fun j _ => mul_le_of_le_one_left (hm j) (hp i j).2)⟩

/-- The upper bound does not need the diagonal condition on the matrix.
All interaction coefficients are held fixed when taking this partial. -/
theorem blendColumnS_bounds (hg : 1 < γ) {p : ι → ι → ℝ} {m : ι → ℝ}
    (hp : ∀ i j, p i j ∈ Icc (0:ℝ) 1) (hm : ∀ i, 0 ≤ m i)
    (hM : ∑ i, m i ≤ 1/2) (l : ι) :
    blendColumnS γ p m l ∈ Icc 0 (4 * shockCoeff γ * (∑ i, m i)^2) := by
  let M := ∑ i, m i
  let C := 2 * shockCoeff γ
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (shockCoeff_pos hg).le
  have hi (i : ι) := blendMass_bounds hp hm i
  have h (i : ι) := a_field_bounds hg (x := blendMass p m i) ⟨(hi i).1,(hi i).2.trans hM⟩
  have hh (i : ι) : deriv (shockFieldS γ (-1)) (blendMass p m i) * p i l ∈ Icc 0 (C*M) :=
    ⟨mul_nonneg (h i).2.1 (hp i l).1,
      (mul_le_of_le_one_right (h i).2.1 (hp i l).2).trans
        ((h i).2.2.trans (mul_le_mul_of_nonneg_left (hi i).2 hC))⟩
  have hs : shockFieldS γ (-1) (blendMass p m l) ≤ C*M^2 :=
    (h l).1.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hi l).1 (hi l).2 _) hC)
  constructor
  · exact add_nonneg (h l).1.1 (Finset.sum_nonneg (fun i _ => mul_nonneg (hm i) (hh i).1))
  · refine (add_le_add hs (Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hh i).2 (hm i)))).trans_eq ?_
    rw [← Finset.sum_mul]
    unfold C M
    ring

theorem blendEntropy_deriv_bounds [DecidableEq ι] (hg : 1 < γ)
    {p : ι → ι → ℝ} {m : ι → ℝ}
    (hp : ∀ i j, p i j ∈ Icc (0:ℝ) 1) (hm : ∀ i, 0 ≤ m i)
    (hM : ∑ i, m i ≤ 1/2) (l : ι) :
    deriv (fun t => blendEntropy γ p (Function.update m l t)) (m l) ∈
      Icc 0 (4 * shockCoeff γ * (∑ i, m i)^2) := by
  rw [(blendEntropy_partial hg p m l).deriv]
  exact blendColumnS_bounds hg hp hm hM l

end Glass
