import Next.JoinLine
import Paper.Sections.Exponent

/-! §3.1 and §4. The argument is the log-pressure increment from
the incident state to the outgoing state. The velocity increment is
the signed incident pressure-to-sound-speed ratio times this curve. -/
open Real
open scoped ContDiff
namespace Glass

noncomputable def wavePsi (γ s : ℝ) :=
  if 0 ≤ s then (exp s - 1) / chi γ s else (exp (alpha γ*s) - 1) / alpha γ

variable {γ : ℝ}

theorem wavePsi_zero (hg : 1 < γ) : wavePsi γ 0 = 0 := by
  rw [wavePsi,ite_eq_left le_rfl,div_eq_iff (chi_pos hg 0).ne',exp_zero,sub_self,zero_mul]

/-- Both branches satisfy f(x)c(x) = exp(a x) - 1. Differentiating this
identity twice needs the value and first derivative of c at zero only. -/
private theorem branch_jet {a A : ℝ} {f c : ℝ → ℝ} (ha : a ≠ 0)
    (hf : ContDiff ℝ 2 f) (hc : ContDiff ℝ 2 c)
    (he : f * c = fun x => exp (a*x) - 1)
    (hc₀ : c 0 = a) (hc₁ : deriv c 0 = a*(a-A)/2) :
    f 0 = 0 ∧ deriv f 0 = 1 ∧ deriv (deriv f) 0 = A := by
  have h₀ : f 0 = 0 := by
    have h := congrFun he 0
    simpa [hc₀,ha] using h
  have df := hf.differentiable (by decide)
  have dc := hc.differentiable (by decide)
  have de (x : ℝ) : HasDerivAt (fun y => exp (a*y)) (exp (a*x)*a) x := by
    simpa using ((hasDerivAt_id' x).const_mul a).exp
  have e₁ (x : ℝ) : deriv f x*c x + f x*deriv c x = exp (a*x)*a := by
    have h := (df x).hasDerivAt.mul (dc x).hasDerivAt
    rw [he] at h
    exact h.unique ((de x).sub_const 1)
  have h₁ : deriv f 0 = 1 := by
    apply mul_right_cancel₀ ha
    simpa [h₀,hc₀] using e₁ 0
  refine ⟨h₀,h₁,?_⟩
  have h := ((hf.differentiable_deriv_two 0).hasDerivAt.mul (dc 0).hasDerivAt).add
    ((df 0).hasDerivAt.mul (hc.differentiable_deriv_two 0).hasDerivAt)
  change HasDerivAt (fun x => deriv f x*c x + f x*deriv c x) _ 0 at h
  rw [funext e₁] at h
  have e₂ := h.unique ((de 0).mul_const a)
  rw [h₀,h₁,hc₀,hc₁,mul_zero,exp_zero] at e₂
  apply mul_right_cancel₀ ha
  linarith only [e₂]

private theorem wavePsi_reg (hg : 1 < γ) :
    ContDiff ℝ 2 (wavePsi γ) ∧ deriv (wavePsi γ) 0 = 1 := by
  let f := fun x : ℝ => (exp (alpha γ*x) - 1) / alpha γ
  let g := fun x : ℝ => (exp x - 1) / chi γ x
  have ha := (alpha_bounds hg).1.ne'
  have hf : ContDiff ℝ 2 f := by unfold f; fun_prop
  have hc : ContDiff ℝ 2 (chi γ) := by
    have h : ContDiff ℝ 2 (fun x : ℝ => alpha γ + (1-alpha γ)*exp x) := by fun_prop
    refine h.sqrt (fun x => ?_)
    rw [← chi_sq hg]
    exact (pow_pos (chi_pos hg x) _).ne'
  have hg' : ContDiff ℝ 2 g :=
    (contDiff_exp.sub contDiff_const).div hc (fun x => (chi_pos hg x).ne')
  have hd : deriv (chi γ) 0 = (1:ℝ)*(1-alpha γ)/2 := by
    have h := ((hc.differentiable (by decide) (-0)).hasDerivAt.comp 0
      (hasDerivAt_id' (0 : ℝ)).neg).unique (chi_neg_deriv hg 0)
    simp only [neg_zero,exp_zero,chi_zero] at h
    linarith only [h]
  obtain ⟨hf₀,hf₁,hf₂⟩ := branch_jet (f := f) (c := fun _ => alpha γ)
    (A := alpha γ) ha hf contDiff_const
    (by funext x; exact div_mul_cancel₀ _ ha) rfl (by simp)
  obtain ⟨hg₀,hg₁,hg₂⟩ := branch_jet (f := g) one_ne_zero hg' hc
    (by funext x; rw [Pi.mul_apply,one_mul]; exact div_mul_cancel₀ _ (chi_pos hg x).ne')
    (chi_zero γ) hd
  have hu : wavePsi γ = fun x => if x ≤ 0 then f x else g x := by
    funext x
    rcases lt_trichotomy x 0 with hx|hx|hx
    · rw [wavePsi,ite_eq_right hx.not_ge,ite_eq_left hx.le]
    · subst x
      rw [wavePsi_zero hg,ite_eq_left le_rfl,hf₀]
    · rw [wavePsi,ite_eq_left hx.le,ite_eq_right hx.not_ge]
  rw [hu]
  obtain ⟨hu₁,hu'⟩ := Tilt.join_line (a := 0)
    (fun _ _ => (hf.of_le (by decide)).contDiffAt)
    (fun _ _ => (hg'.of_le (by decide)).contDiffAt) (hf₀.trans hg₀.symm) (hf₁.trans hg₁.symm)
  refine ⟨?_,(hu' 0).trans ((ite_eq_left le_rfl).trans hf₁)⟩
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl,contDiff_succ_iff_deriv,funext hu']
  refine ⟨hu₁.differentiable one_ne_zero,by simp,?_⟩
  exact (Tilt.join_line (a := 0)
    (fun _ _ => (show ContDiff ℝ 1 (deriv f) from hf.deriv').contDiffAt)
    (fun _ _ => (show ContDiff ℝ 1 (deriv g) from hg'.deriv').contDiffAt)
    (hf₁.trans hg₁.symm) (hf₂.trans hg₂.symm)).1

theorem wavePsi_deriv (hg : 1 < γ) : HasDerivAt (wavePsi γ) 1 0 := by
  obtain ⟨h,h₀⟩ := wavePsi_reg hg
  exact h₀ ▸ (h.differentiable (by decide) 0).hasDerivAt

theorem wavePsi_smooth (hg : 1 < γ) : ContDiff ℝ 2 (wavePsi γ) :=
  (wavePsi_reg hg).1

end Glass
