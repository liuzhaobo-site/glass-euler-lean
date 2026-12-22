import Next.ShockLoss
import Next.ReadyError

open Set Real MeasureTheory
open scoped NNReal
namespace Glass.ForwardGrid

variable {γ : ℝ}

/-- A single integrable majorant for all three errors. -/
theorem shock_majorant (hg : 1 < γ) (M : ℝ) :
    ∃ K : ℝ≥0, ∀ {n : ℕ} {c b R : ℝ} {G : ForwardGrid n c b} {a : G.Input}
      {f : ℝ → ℝ × ℝ} {g : ℝ → ℝ},
      G.Ready R a → 0 < n → 0 ≤ R →
      BoundedVariationOn f (Ioo 0 1) → BoundedVariationOn g (Ioo 0 1) →
      G.u a.x = midSamples n f → G.out a.x = midSamples n g →
      (∀ x ∈ Ioo (0:ℝ) 1, ‖((b,f x,g x) : ShockParam)‖ ≤ M) →
      (∀ x ∈ Ioo (0:ℝ) 1, ‖((b,middleInterp (G.u a.x) x,a.S x-a.z) : ShockParam)‖ ≤ M) →
      (∀ x ∈ Ioo (0:ℝ) 1, 0 < fixedStrength hg b (middleInterp (G.u a.x) x).1 (a.S x-a.z)) →
      ∃ E : ℝ → ℝ, IntegrableOn E (Ioo 0 1) ∧
        (∀ x ∈ Ioo (0:ℝ) 1,
          shockLoss hg b (f x) (middleInterp (G.u a.x) x) (g x) (a.S x-a.z) ≤ E x) ∧
        (∫ x in Ioo (0:ℝ) 1, E x) ≤ K *
          (2*(eVariationOn f (Ioo 0 1)).toReal + (eVariationOn g (Ioo 0 1)).toReal + R*b^6) /
          (n+1:ℝ) := by

  obtain ⟨K,hK⟩ := shockLoss_bound hg M
  refine ⟨K,?_⟩
  intro n c b R G a f g h hn hR hf hg' hu ho hm ht hd
  obtain ⟨h₁,h₂⟩ := h.error hn hR hf hg' hu ho
  have hU := ((((middleInterp_smooth (G.u a.x)).continuous.integrableOn_Icc
    (a := (0:ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self).sub (bv_unit_integrable hf)).norm
  have hS := ((((h.2.1.continuous.sub (continuous_const (y := a.z))).integrableOn_Icc
    (a := (0:ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self).sub (bv_unit_integrable hg')).norm
  refine ⟨fun x => (K:ℝ) * (‖middleInterp (G.u a.x) x - f x‖ + ‖(a.S x-a.z)-g x‖),
    (hU.add hS).const_mul _, fun x hx => hK (hm x hx) (ht x hx) (hd x hx), ?_⟩
  have hadd := integral_add hU hS
  simp only [Pi.sub_apply] at hadd
  rw [integral_const_mul, hadd]
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) K.coe_nonneg).trans_eq (by ring)

end Glass.ForwardGrid
