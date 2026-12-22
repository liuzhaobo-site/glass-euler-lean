import Paper.Basic.Shock
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! §3.1, the exponent 5/3. The independent coordinates are incident log pressure q,
incident velocity v, and *outgoing* entropy S; all three stay fixed as b varies. -/
noncomputable section
open Real
namespace Glass
variable {γ b : ℝ}

def cOut (γ q S b : ℝ) := √γ * exp ((1 - alpha γ) * (q+b) - S / (2*γ))

def sRight (γ q S b : ℝ) := cOut γ q S b * chi γ (-b)

def zOut (γ q v S b : ℝ) :=
  v + (exp (q+b) - exp q) / sRight γ q S b - exp (q+b) / (alpha γ * cOut γ q S b)

def thresholdFactor (γ b : ℝ) :=
  1 - alpha γ * (1 + (1 + 1 / chi γ (-b)) ^ 2)

def zSlope (γ b : ℝ) :=
  (1 - chi γ (-b))^2 / (2 * (1-alpha γ) * chi γ (-b)) * thresholdFactor γ b

theorem cOut_pos (hγ : 1 < γ) (q S b : ℝ) : 0 < cOut γ q S b :=
  mul_pos (Real.sqrt_pos.2 (by linarith)) (exp_pos _)

/-- The physical value √(γ P'/τ') with P' = exp(q+b), τ' = exp((S-q-b)/γ). -/
theorem cOut_eq (hγ : 1 < γ) (q S b : ℝ) :
    cOut γ q S b = √(γ * exp (q+b) / exp ((S-q-b)/γ)) := by
  have hg : 0 < γ := by linarith
  have e : (1-alpha γ)*(q+b)-S/(2*γ) = (q+b-(S-q-b)/γ)/2 := by
    unfold alpha
    field_simp
    ring
  rw [cOut, e, exp_half, exp_sub, ← Real.sqrt_mul hg.le, mul_div_assoc]

theorem sRight_pos (hγ : 1 < γ) (q S b : ℝ) : 0 < sRight γ q S b :=
  mul_pos (cOut_pos hγ _ _ _) (chi_pos hγ _)

theorem chi_neg_lt_one (hγ : 1 < γ) (hb : 0 < b) : chi γ (-b) < 1 := by
  have ha := (alpha_bounds hγ).2
  have he := exp_lt_one_iff.mpr (neg_neg_of_pos hb)
  have he' := mul_lt_mul_of_pos_left he (show 0 < 1-alpha γ by linarith)
  nlinarith [chi_sq hγ (-b)]

theorem cOut_deriv (γ q S b : ℝ) :
    HasDerivAt (cOut γ q S) ((1-alpha γ)*cOut γ q S b) b := by
  have hd := ((((hasDerivAt_id' b).const_add q).const_mul
    (1-alpha γ)).sub_const (S/(2*γ))).exp.const_mul (√γ)
  convert hd using 1
  · rfl
  unfold cOut
  ring

theorem chi_neg_deriv (hγ : 1 < γ) (b : ℝ) :
    HasDerivAt (fun x => chi γ (-x)) (-(1-alpha γ)*exp (-b)/(2*chi γ (-b))) b := by
  have hr : alpha γ + (1-alpha γ)*exp (-b) ≠ 0 := by
    rw [← chi_sq hγ]
    exact (pow_pos (chi_pos hγ _) _).ne'
  have hd := (((hasDerivAt_id' b).neg.exp.const_mul (1-alpha γ)).const_add (alpha γ)).sqrt hr
  convert hd using 1
  · rfl
  change -(1-alpha γ)*exp (-b)/(2*chi γ (-b)) =
    (1-alpha γ)*(exp (-b)*(-1))/(2*chi γ (-b))
  ring

private def slopeLog (γ b : ℝ) :=
  1-alpha γ - (1-alpha γ) * exp (-b) / (2 * chi γ (-b)^2)

private theorem sRight_deriv (hγ : 1 < γ) (q S b : ℝ) :
    HasDerivAt (sRight γ q S) (sRight γ q S b * slopeLog γ b) b := by
  have hz := chi_pos hγ (-b)
  convert (cOut_deriv γ q S b).mul (chi_neg_deriv hγ b) using 1
  · rfl
  unfold sRight slopeLog
  field_simp
  ring

theorem sRight_log_deriv (hγ : 1 < γ) (q S b : ℝ) :
    deriv (fun x => log (sRight γ q S x)) b =
      1-alpha γ + deriv (fun x => log (chi γ (-x))) b := by
  have hz := chi_pos hγ (-b)
  have hs := sRight_pos hγ q S b
  rw [((sRight_deriv hγ q S b).log hs.ne').deriv,
    ((chi_neg_deriv hγ b).log hz.ne').deriv]
  unfold slopeLog
  field_simp
  ring

private theorem slope_algebra {a z y : ℝ} (ha : 0 < 1-a) (hz : 0 < z)
    (hzy : z^2 = a + (1-a)*y) :
    (1-(1-y)*(1-a-(1-a)*y/(2*z^2)))/z-1 =
      (1-z)^2/(2*(1-a)*z) * (1-a*(1+(1+1/z)^2)) := by
  have hy : y = (z^2-a)/(1-a) := (eq_div_iff ha.ne').2 (by linarith)
  rw [hy]
  field_simp
  ring

private theorem slope_eq (hγ : 1 < γ) (b : ℝ) :
    (1-(1-exp (-b))*slopeLog γ b)/chi γ (-b)-1 = zSlope γ b := by
  have ha := (alpha_bounds hγ).2
  exact slope_algebra (by linarith) (chi_pos hγ _) (chi_sq hγ _)

private theorem momentum_algebra {a c z : ℝ} (ha : 0 < a) (hc : 0 < c) (hz : 0 < z)
    (p y t : ℝ) :
    (p*(c*z)-(p-p*y)*(c*z*t))/(c*z)^2 - (p*(a*c)-p*(a*((1-a)*c)))/(a*c)^2 =
    p/c*((1-(1-y)*t)/z-1) := by
  field_simp
  ring

theorem zOut_deriv (hγ : 1 < γ) (q v S b : ℝ) :
    HasDerivAt (zOut γ q v S) (exp (q+b)/cOut γ q S b * zSlope γ b) b := by
  have hp : HasDerivAt (fun x => exp (q+x)) (exp (q+b)) b := by
    simpa using ((hasDerivAt_id' b).const_add q).exp
  have ha := (alpha_bounds hγ).1
  have hc := cOut_pos hγ q S b
  have hs := sRight_pos hγ q S b
  have hv := ((hp.sub_const (exp q)).fun_div (sRight_deriv hγ q S b) hs.ne').const_add v
  have hw := hp.fun_div ((cOut_deriv γ q S b).const_mul (alpha γ)) (mul_pos ha hc).ne'
  convert hv.sub hw using 1
  · rfl
  have he : exp q = exp (q+b)*exp (-b) := by rw [← exp_add, add_neg_cancel_right]
  rw [← slope_eq hγ, he]
  exact (momentum_algebra ha hc (chi_pos hγ (-b)) _ _ _).symm

theorem zOut_normalized (hγ : 1 < γ) (q v S b : ℝ) :
    cOut γ q S b / exp (q+b) * deriv (zOut γ q v S) b =
      (1-(1-exp (-b))*deriv (fun x => log (sRight γ q S x)) b) / chi γ (-b) - 1 ∧
    (1-(1-exp (-b))*deriv (fun x => log (sRight γ q S x)) b) / chi γ (-b) - 1 =
      zSlope γ b := by
  have hs := sRight_pos hγ q S b
  have hc := cOut_pos hγ q S b
  rw [((sRight_deriv hγ q S b).log hs.ne').deriv, mul_div_cancel_left₀ _ hs.ne',
    slope_eq hγ, (zOut_deriv hγ q v S b).deriv]
  exact ⟨by field_simp, rfl⟩

private theorem slope_prefactor_pos (hγ : 1 < γ) (hb : 0 < b) :
    0 < (1 - chi γ (-b))^2 / (2 * (1-alpha γ) * chi γ (-b)) := by
  have ha := (alpha_bounds hγ).2
  have h : 0 < 1 - alpha γ := by linarith
  have hz := chi_pos hγ (-b)
  exact div_pos (pow_pos (sub_pos.mpr (chi_neg_lt_one hγ hb)) _) (by positivity)

theorem zOut_negative (hγ : 5/3 ≤ γ) (hb : 0 < b) (q v S : ℝ) :
    deriv (zOut γ q v S) b < 0 := by
  have hg : 1 < γ := by linarith
  have ha := (alpha_threshold hg).2 hγ
  have hz := chi_neg_lt_one hg hb
  have h1 : 1 < 1 / chi γ (-b) := (one_lt_div (chi_pos hg _)).2 hz
  have h2 : 5 < 1 + (1 + 1 / chi γ (-b))^2 := by nlinarith
  have hn : thresholdFactor γ b < 0 := by
    unfold thresholdFactor
    linarith [mul_lt_mul_of_pos_left h2 (alpha_bounds hg).1]
  rw [(zOut_deriv hg q v S b).deriv]
  exact mul_neg_of_pos_of_neg (div_pos (exp_pos _) (cOut_pos hg _ _ _))
    (mul_neg_of_pos_of_neg (slope_prefactor_pos hg hb) hn)

theorem zOut_positive (hγ : 1 < γ) (hγ' : γ < 5/3) :
    ∃ r : ℝ, 0 < r ∧ ∀ b : ℝ, 0 < b → b < r → ∀ q v S : ℝ,
      0 < deriv (zOut γ q v S) b := by
  have ha : alpha γ < 1/5 := lt_of_not_ge (mt (alpha_threshold hγ).1 hγ'.not_ge)
  have hf : 0 < thresholdFactor γ 0 := by
    simp only [thresholdFactor, neg_zero, chi_zero, div_one]
    linarith
  have hz : ContinuousAt (fun x => chi γ (-x)) 0 := (chi_neg_deriv hγ _).continuousAt
  have hcont : ContinuousAt (thresholdFactor γ) 0 :=
    continuousAt_const.sub (continuousAt_const.mul (continuousAt_const.add
      ((continuousAt_const.add (continuousAt_const.div hz (chi_pos hγ _).ne')).pow 2)))
  obtain ⟨r, hr, hfr⟩ := Metric.eventually_nhds_iff.mp
    (hcont.eventually (lt_mem_nhds hf))
  refine ⟨r, hr, ?_⟩
  intro b hb hb' q v S
  have hp : 0 < thresholdFactor γ b := hfr (by rwa [Real.dist_eq, sub_zero, abs_of_pos hb])
  rw [(zOut_deriv hγ q v S b).deriv]
  exact mul_pos (div_pos (exp_pos _) (cOut_pos hγ _ _ _))
    (mul_pos (slope_prefactor_pos hγ hb) hp)

end Glass

