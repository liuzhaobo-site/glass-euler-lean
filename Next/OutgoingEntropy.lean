import Next.GainVariation
import Next.IncidentChart
import Next.ScalarTVAdd

open Set Real
noncomputable section
namespace Glass

def gainBound (γ b A B : ℝ) := 32*shockCoeff γ*b^2*((1-alpha γ)*A + beta γ*B)

variable {γ : ℝ}

theorem outgoing_entropy (hg : 1 < γ) {b A B : ℝ} (hb : 0 < b) (hb' : b ≤ 1/4)
    {f : ℝ → ℝ × ℝ} {S : ℝ → ℝ} {s : Set ℝ}
    (hf : BoundedVariationOn f s) (hs : BoundedVariationOn S s)
    (h₁ : ∀ x ∈ s, ‖f x‖ ≤ A) (h₂ : ∀ x ∈ s, |S x - entropy γ (reference γ)| ≤ B)
    (h : (1-alpha γ)*A + beta γ*B ≤ b/8) :
    ∃ g : ℝ → ℝ, BoundedVariationOn g s ∧
      (eVariationOn g s).toReal ≤ (eVariationOn S s).toReal +
        gainBound γ b (eVariationOn f s).toReal (eVariationOn S s).toReal ∧
      ∀ x ∈ s, incidentState hg b (f x) (g x) = gasState γ (f x).1 (f x).2 (S x) ∧
        |g x - (entropy γ (reference γ) + jump γ b)| ≤ B + gainBound γ b A B ∧
        fixedStrength hg b (f x).1 (g x) ∈ Icc (b/2) (3*b/2) := by
  obtain ⟨d,hd⟩ := incident_chart hg hb hb' h₁ h₂ h
  have he (x : ℝ) (hx : x ∈ s) : d x ∈ Icc 0 (2*b) :=
    ⟨(half_pos hb).le.trans (hd x hx).1.1,(hd x hx).1.2.trans (by linarith)⟩
  have hvar := incident_gain_tv hg hb' hf hs he (fun x hx => (hd x hx).2.1)
  obtain ⟨hfin,hbnd⟩ := scalar_tv_add_toReal hs hvar (by
    have hα : 0 < 1-alpha γ := by linarith [(alpha_bounds hg).2]
    have hβ := beta_pos hg
    have := shockCoeff_pos hg
    positivity)
  refine ⟨_,hfin,hbnd,?_⟩
  intro x hx
  obtain ⟨h₃,h₄,h₅,h₆⟩ := hd x hx
  refine ⟨h₅,h₆,?_⟩
  have ht := (incidentEntropy_iff hg b (f x).1 (S x+jump γ (d x)) (d x) (S x)).mp
    ⟨h₄,rfl⟩
  rw [← ht.1]
  exact h₃

end Glass
