import Paper.Sections.Inverse
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! §6.1. Variation of the entropy gain at fixed incoming shock speed. -/
open Set
namespace Glass

theorem incident_gain_tv {γ : ℝ} (hg : 1 < γ) {b : ℝ} (hb : b ≤ 1/4)
    {f : ℝ → ℝ × ℝ} {S d : ℝ → ℝ} {s : Set ℝ}
    (hf : BoundedVariationOn f s) (hs : BoundedVariationOn S s)
    (hd : ∀ x ∈ s, d x ∈ Icc 0 (2*b))
    (ht : ∀ x ∈ s, acousticC γ (f x).1 (S x) * chi γ (d x) = chi γ b) :
    eVariationOn (fun x => jump γ (d x)) s ≤ ENNReal.ofReal
      (32*shockCoeff γ*b^2*((1-alpha γ)*(eVariationOn f s).toReal +
        beta γ*(eVariationOn S s).toReal)) := by
  have ha : 0 ≤ 1-alpha γ := by linarith [(alpha_bounds hg).2]
  have hβ := (beta_pos hg).le
  have hk : 0 ≤ 32*shockCoeff γ*b^2 := by
    have := shockCoeff_pos hg
    positivity
  apply iSup_le
  rintro ⟨n,⟨u,hu,hm⟩⟩
  have hsum {E : Type} [MetricSpace E] {g : ℝ → E} (h : BoundedVariationOn g s) :
      (∑ i ∈ Finset.range n, dist (g (u (i+1))) (g (u i))) ≤ (eVariationOn g s).toReal := by
    have hle := ENNReal.toReal_mono h (eVariationOn.sum_le (f := g) (n := n) hu hm)
    rw [ENNReal.toReal_sum (fun _ _ => edist_ne_top _ _)] at hle
    simpa only [← dist_edist] using hle
  simp only [edist_dist]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ i ∈ Finset.range n, 32*shockCoeff γ*b^2*
        ((1-alpha γ)*dist (f (u (i+1))) (f (u i)) +
          beta γ*dist (S (u (i+1))) (S (u i))) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Real.dist_eq,Real.dist_eq,Prod.dist_eq,Real.dist_eq]
      refine (incident_gain_lip hg hb (hd _ (hm (i+1))) (hd _ (hm i))
        (ht _ (hm (i+1))) (ht _ (hm i))).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) ha) le_rfl) hk
    _ ≤ _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (hsum hf) ha) (mul_le_mul_of_nonneg_left (hsum hs) hβ)) hk

end Glass
