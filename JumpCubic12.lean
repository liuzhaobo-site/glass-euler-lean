import CompositionCubic12
import Next.JumpPositive
open Real
open scoped ContDiff
noncomputable section
namespace Glass.Interaction12

theorem jump_composition_cubic {γ : ℝ} (hg : 1 < γ) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ r → 0 ≤ b → b ≤ r →
      |jump γ (a+b)-jump γ a-jump γ b| ≤ C*a*b*(a+b) := by
  have hj : ContDiff ℝ 3 (jump γ) := by
    have he : jump γ = fun z => (γ+1)*z+2*γ*(log (chi γ (-z))-log (chi γ z)) := by
      funext z
      rw [jump,log_div (chi_pos hg _).ne' (chi_pos hg _).ne']
    rw [he]
    have hc : ContDiff ℝ 3 (fun z => log (chi γ z)) := (logChi_smooth hg).of_le (by decide)
    exact (contDiff_const.mul contDiff_id).add (contDiff_const.mul ((hc.comp contDiff_id.neg).sub hc))
  have h₁ : deriv (jump γ) 0 = 0 := by simp [(jump_deriv hg 0).deriv]
  have hm : IsLocalMin (deriv (jump γ)) 0 :=
    Filter.Eventually.of_forall fun x => h₁.trans_le (jump_strictMono hg).monotone.deriv_nonneg
  obtain ⟨r,C,hr,hC,h⟩ := composition_cubic (R := fun _ => 1) hj contDiff_const (jump_zero γ) rfl
    (by simp [hm.deriv_eq_zero,h₁])
  exact ⟨r,C,hr,hC,fun a b ha ha' hb hb' => by simpa using h a b ha ha' hb hb'⟩
end Glass.Interaction12
