import Next.BehindReduction
import Next.TraceSignEstimate

open Real
namespace Glass

theorem velocity_remainder {γ b : ℝ} (hg : 1 < γ) (hb : 0 < b)
    {q v S : ℝ → ℝ} {x u z w : ℝ} (hq : HasDerivAt q u x)
    (hv : HasDerivAt v z x) (hs : HasDerivAt S w x) (h : q x ≤ 1) :
    let P := fun y => exp (fixedLogP hg b (q y) (S y))
    let V := fun y => fixedVelocity hg b (q y) (v y) (S y)
    |deriv V x + deriv P x / chi γ b| ≤ (1+exp 1)*‖(u,z)‖ := by
  intro P V
  have hP := (fixedLogP_along hg b hq hs).exp
  have hV := hv.sub ((hP.sub hq.exp).div_const (chi γ b))
  have h₁ : deriv V x + deriv P x / chi γ b = z + exp (q x)*u / chi γ b := by
    have he : deriv V x = z - (deriv P x - exp (q x)*u) / chi γ b := by
      unfold P
      rw [hP.deriv]
      exact hV.deriv
    rw [he]
    ring
  have hχ := chi_pos hg b
  rw [h₁,add_mul,one_mul]
  refine (abs_add_le _ _).trans (add_le_add (norm_snd_le (u,z)) ?_)
  rw [abs_div,abs_mul,abs_of_pos hχ,abs_of_pos (exp_pos _)]
  calc
    _ ≤ exp (q x) * |u| := div_le_self (by positivity)
      (by simpa using (div_le_iff₀ hχ).mp (inv_chi_le hg hb))
    _ ≤ _ := mul_le_mul (exp_le_exp.mpr h) (norm_fst_le (u,z))
      (abs_nonneg _) (exp_pos _).le

end Glass
