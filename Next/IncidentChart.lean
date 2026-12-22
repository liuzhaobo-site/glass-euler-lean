import Next.FixedRH
import Paper.Sections.Inverse
import Paper.Sections.PrincipalDrift

/-! §6.1. Recover the incident state from the outgoing entropy at
speed −χ(b), with a quantitative bound relative to the reference shock. -/
open Real Set
namespace Glass

variable {γ : ℝ}

theorem incident_chart (hg : 1 < γ) {b A B : ℝ} (hb : 0 < b) (hb' : b ≤ 1/4)
    {f : ℝ → ℝ × ℝ} {S : ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ x ∈ s, ‖f x‖ ≤ A) (hs : ∀ x ∈ s, |S x - entropy γ (reference γ)| ≤ B)
    (h : (1-alpha γ)*A + beta γ*B ≤ b/8) :
    ∃ d : ℝ → ℝ, ∀ x ∈ s, d x ∈ Icc (b/2) (3*b/2) ∧
      acousticC γ (f x).1 (S x) * chi γ (d x) = chi γ b ∧
      incidentState hg b (f x) (S x + jump γ (d x)) = gasState γ (f x).1 (f x).2 (S x) ∧
      |S x + jump γ (d x) - (entropy γ (reference γ) + jump γ b)| ≤
        B + 32*shockCoeff γ*b^2*((1-alpha γ)*A + beta γ*B) := by
  have hp : pressure γ (reference γ) = 1 :=
    pressure_conserved hg (w := triple γ 0 1) (one_pos.trans hg)
  have hr := acousticC_reference hg
  rw [hp,log_one] at hr
  have ha : 0 < 1-alpha γ := by linarith [(alpha_bounds hg).2]
  have ht := beta_pos hg
  have hw (x : ℝ) (hx : x ∈ s) :
      (1-alpha γ)*|(f x).1| + beta γ*|S x - entropy γ (reference γ)| ≤
        (1-alpha γ)*A + beta γ*B := by
    have hq : |(f x).1| ≤ A := by
      rw [← Real.norm_eq_abs]
      exact (norm_fst_le _).trans (hf x hx)
    exact add_le_add (mul_le_mul_of_nonneg_left hq ha.le)
      (mul_le_mul_of_nonneg_left (hs x hx) ht.le)
  have hl (x : ℝ) (hx : x ∈ s) : |log (acousticC γ (f x).1 (S x))| ≤ b/8 := by
    have he : log (acousticC γ (f x).1 (S x)) =
        (1-alpha γ)*(f x).1 - beta γ*(S x - entropy γ (reference γ)) := by
      have h₀ := congrArg log hr
      have hγ := sqrt_pos.mpr (zero_lt_one.trans hg)
      rw [acousticC,cOut,log_mul hγ.ne' (exp_pos _).ne',log_exp,log_one] at h₀
      rw [acousticC,cOut,log_mul hγ.ne' (exp_pos _).ne',log_exp,beta]
      simp only [div_eq_mul_inv] at h₀ ⊢
      linarith only [h₀]
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos ht]
    exact (hw x hx).trans h
  choose! d hd using fun x hx => incident_strength hg hb (hl x hx)
  refine ⟨d, fun x hx => ?_⟩
  obtain ⟨he,_,h₁,h₂,_⟩ := hd x hx
  refine ⟨⟨h₁,h₂⟩,he,?_,?_⟩
  · have hi := (incidentEntropy_iff hg b (f x).1 (S x + jump γ (d x)) (d x) (S x)).mp
      ⟨he,rfl⟩
    rw [incidentState,← hi.2]
  · have hgain := incident_gain_lip hg hb'
      (show d x ∈ Icc 0 (2*b) from ⟨by linarith,by linarith⟩)
      (show b ∈ Icc 0 (2*b) from ⟨hb.le,by linarith⟩) he
      (show acousticC γ 0 (entropy γ (reference γ)) * chi γ b = chi γ b by rw [hr,one_mul])
    rw [sub_zero] at hgain
    rw [show S x + jump γ (d x) - (entropy γ (reference γ) + jump γ b) =
      (S x - entropy γ (reference γ)) + (jump γ (d x) - jump γ b) by ring]
    have hcoeff := shockCoeff_pos hg
    exact (abs_add_le _ _).trans (add_le_add (hs x hx)
      (hgain.trans (mul_le_mul_of_nonneg_left (hw x hx) (by positivity))))

end Glass
