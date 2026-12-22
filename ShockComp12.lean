import CompositionCubic12
import Paper.Sections.Exponent
open Real
open scoped ContDiff
noncomputable section
namespace Glass.Interaction12

def shockF (γ x : ℝ) := (1-exp (-x))/chi γ (-x)
def shockR (γ x : ℝ) := exp (-x)*chi γ x/chi γ (-x)

private theorem chi_reg {γ : ℝ} (hg : 1 < γ) : ContDiff ℝ 3 (chi γ) := by
  have h : ContDiff ℝ 3 (fun x : ℝ => alpha γ+(1-alpha γ)*exp x) := by fun_prop
  refine h.sqrt (fun x => ?_)
  rw [← chi_sq hg]
  exact (pow_pos (chi_pos hg x) _).ne'

private theorem shockF_reg {γ : ℝ} (hg : 1 < γ) : ContDiff ℝ 3 (shockF γ) := by
  have h := (chi_reg hg).comp (contDiff_id.neg : ContDiff ℝ 3 (fun x : ℝ => -x))
  exact (show ContDiff ℝ 3 (fun x : ℝ => 1-exp (-x)) by fun_prop).div h
    (fun x => (chi_pos hg (-x)).ne')

private theorem shockR_reg {γ : ℝ} (hg : 1 < γ) : ContDiff ℝ 2 (shockR γ) := by
  have hc : ContDiff ℝ 2 (chi γ) := (chi_reg hg).of_le (by decide)
  exact ((show ContDiff ℝ 2 (fun x : ℝ => exp (-x)) by fun_prop).mul hc).div
    (hc.comp (contDiff_id.neg : ContDiff ℝ 2 (fun x : ℝ => -x))) (fun x => (chi_pos hg (-x)).ne')

private theorem neg_chi_jet {γ : ℝ} (hg : 1 < γ) :
    HasDerivAt (fun x => chi γ (-x)) (-(1-alpha γ)/2) 0 := by
  convert chi_neg_deriv hg 0 using 1
  simp

private theorem pos_chi_jet {γ : ℝ} (hg : 1 < γ) : HasDerivAt (chi γ) ((1-alpha γ)/2) 0 := by
  have hr : alpha γ+(1-alpha γ)*exp (0:ℝ) ≠ 0 := by
    rw [← chi_sq hg]; exact (pow_pos (chi_pos hg 0) _).ne'
  have h := (((hasDerivAt_id' (0:ℝ)).exp.const_mul (1-alpha γ)).const_add (alpha γ)).sqrt hr
  have hrad : alpha γ+(1-alpha γ) = 1 := by ring
  convert h using 1 <;> first | rfl | simp [chi,hrad] | ring

private theorem shockF_jet {γ : ℝ} (hg : 1 < γ) :
    deriv (shockF γ) 0 = 1 ∧ deriv (deriv (shockF γ)) 0 = -alpha γ := by
  let f := shockF γ
  let c := fun x => chi γ (-x)
  have hf := shockF_reg hg
  have hc := (chi_reg hg).comp (contDiff_id.neg : ContDiff ℝ 3 (fun x : ℝ => -x))
  have h₀ : f 0 = 0 := by simp [f,shockF]
  have h₁ : c 0 = 1 := by simp [c]
  have hc₁ : deriv c 0 = -(1-alpha γ)/2 := (neg_chi_jet hg).deriv
  have hprod : f*c = fun x => 1-exp (-x) := by
    funext x
    exact div_mul_cancel₀ _ (chi_pos hg (-x)).ne'
  have df : Differentiable ℝ f := hf.differentiable (by decide)
  have dc : Differentiable ℝ c := hc.differentiable (by decide)
  have de (x : ℝ) : HasDerivAt (fun x => 1-exp (-x)) (exp (-x)) x := by
    simpa using ((hasDerivAt_id' x).neg.exp).const_sub 1
  have he (x : ℝ) : deriv f x*c x+f x*deriv c x = exp (-x) := by
    have h := (df x).hasDerivAt.mul (dc x).hasDerivAt
    rw [hprod] at h
    exact h.unique (de x)
  have hF₁ : deriv f 0 = 1 := by simpa [h₀,h₁] using he 0
  have hf₃ : ContDiff ℝ (2+1) f := hf
  have hfd' : ContDiff ℝ 2 (deriv f) := hf₃.deriv'
  have hfd : Differentiable ℝ (deriv f) := hfd'.differentiable (by decide)
  have hc₃ : ContDiff ℝ (2+1) c := hc
  have hcd' : ContDiff ℝ 2 (deriv c) := hc₃.deriv'
  have hcd : Differentiable ℝ (deriv c) := hcd'.differentiable (by decide)
  have h := ((hfd 0).hasDerivAt.mul (dc 0).hasDerivAt).add ((df 0).hasDerivAt.mul (hcd 0).hasDerivAt)
  change HasDerivAt (fun x => deriv f x*c x+f x*deriv c x) _ 0 at h
  rw [funext he] at h
  have hh := h.unique ((hasDerivAt_id' (0:ℝ)).neg.exp)
  simp [h₀,h₁,hF₁,hc₁] at hh
  exact ⟨hF₁,by linarith⟩

private theorem shockR_jet {γ : ℝ} (hg : 1 < γ) : deriv (shockR γ) 0 = -alpha γ := by
  have h := (((hasDerivAt_id' (0:ℝ)).neg.exp).mul (pos_chi_jet hg)).div (neg_chi_jet hg) (by simp)
  have he : HasDerivAt (shockR γ) (-alpha γ) 0 := by
    convert h using 1
    · rfl
    · simp [Pi.mul_apply]; ring
  exact he.deriv

theorem shock_velocity_composition {γ : ℝ} (hg : 1 < γ) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ r → 0 ≤ b → b ≤ r →
      |shockF γ (a+b)-shockF γ a-shockR γ a*shockF γ b| ≤ C*a*b*(a+b) := by
  obtain ⟨h₁,h₂⟩ := shockF_jet hg
  exact composition_cubic (shockF_reg hg) (shockR_reg hg) (by simp [shockF]) (by simp [shockR])
    (by rw [h₁,h₂,shockR_jet hg,mul_one])

def leftShockF (γ x : ℝ) := -shockF γ (-x)
def leftShockR (γ x : ℝ) := shockR γ (-x)

/-- The left-shock normalized composition is the reflected right-shock
jet, with the sign of the quadratic coefficient reversed. -/
theorem left_shock_velocity_composition {γ : ℝ} (hg : 1 < γ) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ r → 0 ≤ b → b ≤ r →
      |leftShockF γ (a+b)-leftShockF γ a-leftShockR γ a*leftShockF γ b| ≤ C*a*b*(a+b) := by
  have hf := shockF_reg hg
  have hR := shockR_reg hg
  have hg' : ContDiff ℝ 3 (leftShockF γ) := (hf.comp contDiff_id.neg).neg
  have hW : ContDiff ℝ 2 (leftShockR γ) := hR.comp contDiff_id.neg
  have hd (x : ℝ) : deriv (leftShockF γ) x = deriv (shockF γ) (-x) := by
    have hn : HasDerivAt (fun x : ℝ => -x) (-1) x := (hasDerivAt_id' x).neg
    have hh := ((hf.differentiable (by decide) (-x)).hasDerivAt.comp (h := fun x : ℝ => -x) x hn).neg
    have h := hh.deriv
    change deriv (leftShockF γ) x = _ at h
    simpa using h
  have hd₁ := (shockF_jet hg).1
  have hd₂ := (shockF_jet hg).2
  have hf₃ : ContDiff ℝ (2+1) (shockF γ) := hf
  have hf' : ContDiff ℝ 2 (deriv (shockF γ)) := hf₃.deriv'
  have hn : HasDerivAt (fun x : ℝ => -x) (-1) 0 := (hasDerivAt_id' (0:ℝ)).neg
  have hh := (hf'.differentiable (by decide) (-0)).hasDerivAt.comp (h := fun x : ℝ => -x) 0 hn
  have hW' := (hR.differentiable (by decide) (-0)).hasDerivAt.comp (h := fun x : ℝ => -x) 0 hn
  have hjet : deriv (deriv (leftShockF γ)) 0 = deriv (leftShockR γ) 0*deriv (leftShockF γ) 0 := by
    rw [funext hd]
    change deriv (fun x => deriv (shockF γ) (-x)) 0 = deriv (leftShockR γ) 0 * deriv (shockF γ) (-0)
    have ha : deriv (fun x => deriv (shockF γ) (-x)) 0 = alpha γ := by
      have h := hh.deriv
      change deriv (fun x => deriv (shockF γ) (-x)) 0 = _ at h
      simpa [hd₂] using h
    have hW'' : deriv (leftShockR γ) 0 = alpha γ := by
      have h := hW'.deriv
      change deriv (leftShockR γ) 0 = _ at h
      simpa [shockR_jet hg] using h
    rw [ha,hW'',neg_zero,hd₁,mul_one]
  exact composition_cubic hg' hW (by simp [leftShockF,shockF]) (by simp [leftShockR,shockR]) hjet
end Glass.Interaction12
