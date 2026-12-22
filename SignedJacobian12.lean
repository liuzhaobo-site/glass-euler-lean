import SignedWave12
open Real
noncomputable section
namespace Glass.Interaction12

theorem signedPsi_zero (γ : ℝ) : signedPsi γ 0 = 0 := by simp [signedPsi]

theorem signedPsi_deriv {γ : ℝ} (hg : 1 < γ) : HasDerivAt (signedPsi γ) 1 0 := by
  have hc : ContDiff ℝ 1 (chi γ) := by
    have h : ContDiff ℝ 1 (fun x : ℝ => alpha γ+(1-alpha γ)*exp x) := by fun_prop
    refine h.sqrt (fun x => ?_)
    rw [← chi_sq hg]; exact (pow_pos (chi_pos hg x) _).ne'
  have h := (((hasDerivAt_id' (0:ℝ)).exp).sub_const 1).div
    ((hc.differentiable one_ne_zero 0).hasDerivAt) (chi_pos hg 0).ne'
  convert h using 1 <;> first | rfl | simp [signedPsi]

variable {γ : ℝ}
theorem signedFan_deriv (hg : 1 < γ) (p a : ℝ × ℝ × ℝ) :
    fderiv ℝ (signedFan γ p) 0 a =
      (-a.1+a.2.2, (exp p.1 / acousticC γ p.1 p.2.2)*(a.1+a.2.2), a.2.1) := by
  have hd : ContDiff ℝ 2 (signedFan γ p) := (signedFan_reg hg).comp
    ((contDiff_const (c := p)).prodMk contDiff_id)
  have hl : HasDerivAt (fun t : ℝ => t • a) a 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const a
  apply ((hd.differentiable (by decide) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
    (by simp)).unique
  have ht (x : ℝ) : HasDerivAt (fun t : ℝ => t*x) x 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (0:ℝ)).mul_const x
  let J := jump γ
  have hJ : HasDerivAt J 0 0 := by
    simpa using jump_deriv hg 0
  have hj (x : ℝ) : HasDerivAt (fun t : ℝ => J (-(t*x))) 0 0 := by
    simpa only [zero_mul] using! hJ.comp_of_eq 0 (ht x).neg (by simp)
  have hw (x : ℝ) : HasDerivAt (fun t : ℝ => signedPsi γ (-(t*x))) (-x) 0 := by
    simpa only [one_mul] using! (signedPsi_deriv hg).comp_of_eq 0 (ht x).neg (by simp)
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
  have hv : HasDerivAt (fun t : ℝ => p.2.1 - m*signedPsi γ (-(t*a.1)) -
      u t*signedPsi γ (-(t*a.2.2))) (m*(a.1+a.2.2)) 0 := by
    have h := (((hw a.1).const_mul m).const_sub p.2.1).sub (hu.hasDerivAt.mul (hw a.2.2))
    simpa only [zero_mul,neg_zero,signedPsi_zero γ,mul_zero,zero_add,hu₀,mul_neg,
      neg_neg,sub_neg_eq_add,mul_add] using! h
  exact hq.prodMk (hv.prodMk hS)

theorem signedFan_injective (hg : 1 < γ) (p : ℝ × ℝ × ℝ) :
    Function.Injective (fderiv ℝ (signedFan γ p) 0) := by
  intro a b h
  rw [signedFan_deriv hg,signedFan_deriv hg,Prod.mk.injEq,Prod.mk.injEq] at h
  have hm := div_pos (exp_pos p.1) (acousticC_pos hg p.1 p.2.2)
  have he := mul_left_cancel₀ hm.ne' h.2.1
  exact Prod.ext (by linarith only [he,h.1]) (Prod.ext h.2.2 (by linarith only [he,h.1]))

end Glass.Interaction12
