import Next.SpaceWave
import Mathlib.Analysis.Calculus.Deriv.Prod

open Real
namespace Glass

/-- End state after resolving the three families in spatial order. -/
noncomputable def fanEnd (γ : ℝ) (p a : ℝ × ℝ × ℝ) :=
  spaceWave γ 2 a.2.2 (spaceWave γ 1 a.2.1 (spaceWave γ 0 a.1 p))

variable {γ : ℝ}

theorem fanEnd_zero (hg : 1 < γ) (p : ℝ × ℝ × ℝ) : fanEnd γ p 0 = p := by
  simp [fanEnd,spaceWave_zero hg]

theorem fanEnd_smooth (hg : 1 < γ) :
    ContDiff ℝ 2 (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => fanEnd γ z.1 z.2) := by
  have hp : ContDiff ℝ 2 (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) := contDiff_fst
  have ha : ContDiff ℝ 2 (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.2) := contDiff_snd
  have h₀ := (spaceWave_smooth hg 0).comp (ha.fst.prodMk hp)
  have h₁ := (spaceWave_smooth hg 1).comp (ha.snd.fst.prodMk h₀)
  exact (spaceWave_smooth hg 2).comp (ha.snd.snd.prodMk h₁)

/-- The acoustic amplitudes contribute their sum to the velocity
derivative and their signed difference to the log-pressure derivative. -/
theorem fanEnd_deriv (hg : 1 < γ) (p a : ℝ × ℝ × ℝ) :
    fderiv ℝ (fanEnd γ p) 0 a =
      (-a.1+a.2.2, (exp p.1 / acousticC γ p.1 p.2.2)*(a.1+a.2.2), a.2.1) := by
  have hd : ContDiff ℝ 2 (fanEnd γ p) := (fanEnd_smooth hg).comp
    ((contDiff_const (c := p)).prodMk contDiff_id)
  have hl : HasDerivAt (fun t : ℝ => t • a) a 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const a
  apply ((hd.differentiable (by decide) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
    (by simp)).unique
  have ht (x : ℝ) : HasDerivAt (fun t : ℝ => t*x) x 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (0:ℝ)).mul_const x
  let J := fun s : ℝ => jump γ (max s 0)
  have hmin : IsLocalMin J 0 := by
    apply Filter.Eventually.of_forall
    intro x
    exact (jump_strictMono hg).monotone (by simp)
  have hJ : HasDerivAt J 0 0 := by
    have h : HasDerivAt J (deriv J 0) 0 :=
      ((jump_positive_smooth hg).differentiable (by decide) 0).hasDerivAt
    rwa [hmin.deriv_eq_zero] at h
  have hj (x : ℝ) : HasDerivAt (fun t : ℝ => J (-(t*x))) 0 0 := by
    simpa only [zero_mul] using! hJ.comp_of_eq 0 (ht x).neg (by simp)
  have hw (x : ℝ) : HasDerivAt (fun t : ℝ => wavePsi γ (-(t*x))) (-x) 0 := by
    simpa only [one_mul] using! (wavePsi_deriv hg).comp_of_eq 0 (ht x).neg (by simp)
  let q := fun t : ℝ => p.1 - t*a.1 + t*a.2.2
  let S := fun t : ℝ => p.2.2 + J (-(t*a.1)) + t*a.2.1 - J (-(t*a.2.2))
  have hq : HasDerivAt q (-a.1+a.2.2) 0 := ((ht a.1).const_sub p.1).add (ht a.2.2)
  have hS : HasDerivAt S a.2.1 0 := by
    simpa only [zero_add,sub_zero] using! (((hj a.1).const_add p.2.2).add
      (ht a.2.1)).sub (hj a.2.2)
  let R := fun z : ℝ × ℝ => exp z.1 / acousticC γ z.1 z.2
  have hr : ContDiff ℝ 2 R := by
    simp only [R,pressure_div_c hg,gasH]
    fun_prop
  let m := R (p.1,p.2.2)
  let u := fun t => R (q t,S t)
  have hu : DifferentiableAt ℝ u 0 :=
    (hr.differentiable (by decide) _).comp 0 (hq.prodMk hS).differentiableAt
  have hu₀ : u 0 = m := by simp [u,m,q,S,J]
  have hv : HasDerivAt (fun t : ℝ => p.2.1 - m*wavePsi γ (-(t*a.1)) -
      u t*wavePsi γ (-(t*a.2.2))) (m*(a.1+a.2.2)) 0 := by
    have h := (((hw a.1).const_mul m).const_sub p.2.1).sub (hu.hasDerivAt.mul (hw a.2.2))
    simpa only [zero_mul,neg_zero,wavePsi_zero hg,mul_zero,zero_add,hu₀,mul_neg,
      neg_neg,sub_neg_eq_add,mul_add] using! h
  exact hq.prodMk (hv.prodMk hS)

theorem fanEnd_injective (hg : 1 < γ) (p : ℝ × ℝ × ℝ) :
    Function.Injective (fderiv ℝ (fanEnd γ p) 0) := by
  intro a b h
  rw [fanEnd_deriv hg,fanEnd_deriv hg,Prod.mk.injEq,Prod.mk.injEq] at h
  have hm := div_pos (exp_pos p.1) (acousticC_pos hg p.1 p.2.2)
  have he := mul_left_cancel₀ hm.ne' h.2.1
  exact Prod.ext (by linarith only [he,h.1]) (Prod.ext h.2.2 (by linarith only [he,h.1]))

end Glass
