import Next.JoinLine
import Paper.Sections.Inverse
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Real
open scoped ContDiff
namespace Glass

/-- Only compressions produce entropy. The entropy increment and its
first two derivatives match the zero branch at zero strength. -/
theorem jump_positive_smooth {γ : ℝ} (hg : 1 < γ) :
    ContDiff ℝ 2 (fun s : ℝ => jump γ (max s 0)) := by
  have hj : ContDiff ℝ 2 (jump γ) := by
    have he : jump γ = fun x => (γ+1)*x + 2*γ*(log (chi γ (-x)) - log (chi γ x)) := by
      funext x
      rw [jump, log_div (chi_pos hg _).ne' (chi_pos hg _).ne']
    rw [he]
    have hc := (logChi_smooth hg).of_le (show (2 : ℕ∞ω) ≤ ∞ by decide)
    exact (contDiff_const.mul contDiff_id).add
      (contDiff_const.mul ((hc.comp contDiff_id.neg).sub hc))
  have h₁ : deriv (jump γ) 0 = 0 := by simp [(jump_deriv hg 0).deriv]
  have hm : IsLocalMin (deriv (jump γ)) 0 :=
    Filter.Eventually.of_forall fun x => h₁.trans_le (jump_strictMono hg).monotone.deriv_nonneg
  let f := fun _ : ℝ => (0 : ℝ)
  have hf : ContDiff ℝ 2 f := contDiff_const
  have he : (fun s : ℝ => jump γ (max s 0)) =
      fun s => if s ≤ 0 then f s else jump γ s := by
    funext s
    rcases le_or_gt s 0 with h|h
    · rw [max_eq_right h,jump_zero,ite_eq_left h]
    · rw [max_eq_left h.le,ite_eq_right h.not_ge]
  have hd : deriv f 0 = deriv (jump γ) 0 := by simp [f,h₁]
  obtain ⟨hu,hu'⟩ := Tilt.join_line (a := 0) (f := f) (g := jump γ)
    (fun _ _ => (hf.of_le (by decide)).contDiffAt)
    (fun _ _ => (hj.of_le (by decide)).contDiffAt) (jump_zero γ).symm hd
  rw [he,show (2 : ℕ∞ω) = 1 + 1 from rfl,contDiff_succ_iff_deriv,funext hu']
  refine ⟨hu.differentiable one_ne_zero,by simp,?_⟩
  exact (Tilt.join_line (a := 0) (f := deriv f) (g := deriv (jump γ))
    (fun _ _ => (show ContDiff ℝ 1 (deriv f) from hf.deriv').contDiffAt)
    (fun _ _ => (show ContDiff ℝ 1 (deriv (jump γ)) from hj.deriv').contDiffAt)
    hd (by simp [f,hm.deriv_eq_zero])).1

end Glass
