import Next.TiltSpectrum
import Next.InversePolynomial
import Next.FluxCube

open Real
namespace Glass

variable {γ b M : ℝ} {u : State}

theorem gap_square (hg : 1 < γ) (hb : 0 < b) (hu : Physical γ u)
    (h : 1 / √(γ*pressure γ u/u 0) < (1-b/32)/chi γ b) :
    b/16 ≤ γ*pressure γ u/u 0 * (1/chi γ b)^2 - 1 := by
  let a := γ*pressure γ u/u 0
  have hγ := zero_lt_one.trans hg
  have ha : 0 < a := div_pos (mul_pos hγ hu.2) hu.1
  have hc := chi_pos hg b
  have h₁ : 1 < (1-b/32)*(√a/chi γ b) := by
    rw [← mul_div_assoc,lt_div_iff₀ hc]
    exact (div_lt_div_iff₀ (sqrt_pos.mpr ha) hc).mp h
  have h₂ : 1 < √a/chi γ b :=
    h₁.trans_le (mul_le_of_le_one_left (by positivity) (by linarith))
  have h₃ : 1+b/32 ≤ √a/chi γ b := by
    linarith only [h₁,mul_lt_mul_of_pos_left h₂ hb]
  have h₄ := pow_le_pow_left₀ (by positivity) h₃ 2
  rw [div_pow,sq_sqrt ha.le] at h₄
  change b/16 ≤ a * (1/chi γ b)^2 - 1
  rw [div_pow,one_pow,← mul_div_assoc,mul_one]
  nlinarith only [h₄,sq_nonneg b]

theorem gammaFlux_lower (hg : 1 < γ) (hb : 0 < b) (hb' : b ≤ 1) (hu : Physical γ u)
    (h : 1 / √(γ*pressure γ u/u 0) < (1-b/32)/chi γ b)
    (hM : ‖fderiv ℝ (flux γ) u‖ ≤ M) (w : State) :
    ‖w‖ ≤ ((1+16*(M+M*M))/b) * ‖fderiv ℝ (gammaFlux γ b) u w‖ := by
  rw [gammaFlux_deriv hu]
  exact inverse_polynomial_bound _ (flux_cube hu) hb hb'
    (div_pos one_pos (chi_pos hg b)) (inv_chi_le hg hb) (gap_square hg hb hu h) hM w

end Glass
