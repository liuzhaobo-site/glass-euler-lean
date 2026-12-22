import Next.SlopeBox
import Next.CrossRemainder
import Next.LabelError

open Set
namespace Glass.Tilt
variable {M h ρ : ℝ} {X P : Labels}

theorem slopeBox.size (hp : slopeBox M P) (hm : 1 ≤ M) (i : Bool) (p : ℝ × ℝ) :
    ‖P i p‖ ≤ 2*M := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le]
  obtain ⟨⟨ha,hb⟩,hc⟩ := hp i p
  exact ⟨⟨by linarith only [hm,ha],by linarith only [hm,hb]⟩,by linarith only [hm,hc]⟩

theorem args_error (hx : admissible M X) (hp : slopeBox M P) (hm : 1 ≤ M)
    (i : Bool) {t : ℝ} (ht : t ∈ Icc (-h) h) {x y : ℝ} (hy : |y-x| ≤ ρ) :
    ‖localArgs X i (t,y) - localArgs X i (t,x) - (y-x) • tangentArgs X P i (t,x)‖ ≤
      (3+8*M) * labelError h X P (3*ρ) * |y-x| := by
  have hb := hx.rates_bdd hm (hp.size hm) h (3*ρ)
  have hn := labelError_nonneg hb
  have h₁ := rate_control hb i ht (show |y-x| ≤ 3*ρ by linarith only [hy,abs_nonneg (y-x)])
  have hl := hx.cross_lip i t y x
  have h₂ := rate_control hb (!i) ht
    (hl.trans (mul_le_mul_of_nonneg_left hy (by norm_num)))
  simp only [residual,orbit,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Real.norm_eq_abs,max_le_iff] at h₁ h₂
  have hm₁ : flowX X (!i) (t,crossLabel X i (t,y)) = flowX X i (t,y) := hx.meet i (t,y)
  have hm₂ : flowX X (!i) (t,crossLabel X i (t,x)) = flowX X i (t,x) := hx.meet i (t,x)
  rw [hm₁,hm₂] at h₂
  have hs := hp (!i) (t,crossLabel X i (t,x))
  have hcross := (cross_remainder hs.1.1 hs.2 hl
    (E := labelError h X P (3*ρ)) (a := (P i (t,x)).1) (dx := flowX X i (t,y) - flowX X i (t,x))
    (dz := (X (!i) (t,crossLabel X i (t,y))).2 - (X (!i) (t,crossLabel X i (t,x))).2)
    (by rw [mul_comm (P i (t,x)).1]; exact h₁.1)
    (by rw [mul_comm (P (!i) (t,crossLabel X i (t,x))).1]; exact h₂.1)
    (by rw [mul_comm (P (!i) (t,crossLabel X i (t,x))).2]; exact h₂.2) hn).2
  have hle := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hn
    (show 1 ≤ 3+8*M by linarith only [hm])) (abs_nonneg (y-x))
  simp only [localArgs,tangentArgs,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,Real.norm_eq_abs,max_le_iff]
  refine ⟨h₁.1.trans hle,h₁.2.trans hle,?_⟩
  rw [mul_comm (y-x)]
  exact hcross

end Glass.Tilt

