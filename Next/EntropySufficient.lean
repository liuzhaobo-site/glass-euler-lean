import Next.LinearEntropy
import Next.TestTranslate
import Next.CompactRange

open Set MeasureTheory
namespace Glass

def EntropyTests (γ L T : ℝ) (U : Path) : Prop :=
  ∀ E Q, EntropyPair γ E Q → ∀ φ, IsTest L T φ → (∀ z, 0 ≤ φ z) →
    0 ≤ weak L T U E Q φ

theorem admissible_of_tests {γ L T : ℝ} {U : Path} {K : Set State}
    (hg : 1 < γ) (hc : IsCompact K) (hk : K ⊆ {u | Physical γ u})
    (hu : CompactRange L T K U) (h : EntropyTests γ L T U) :
    Admissible γ L T U := by
  refine ⟨hu.1, ⟨K,hc,hk,hu.2⟩,?_,h⟩
  intro i φ hφ
  let D := (EuclideanSpace.proj i : State →L[ℝ] ℝ)
  let F := fun u => D (flux γ u)
  have he : EntropyPair γ D F := linear_entropy hg D
  have hz (ψ : Test) (hj : IsTest L T ψ) (hp : ∀ z, 0 ≤ ψ z) :
      weak L T U D F ψ = 0 := by
    have hu' := h _ _ (linear_entropy hg (-D)) ψ hj hp
    have hneg : weak L T U (⇑(-D)) (fun u => (-D) (flux γ u)) ψ =
        -weak L T U D F ψ := by
      unfold weak
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with z
      simp only [F,neg_apply]
      ring
    rw [hneg] at hu'
    exact le_antisymm (neg_nonneg.mp hu') (h _ _ he ψ hj hp)
  obtain ⟨ψ,hψ,hp,ha,hb⟩ := test_translate_nonneg hφ
  have ht := weak_test_add hφ hψ (range_pair_integrable hg hu hc hk he hφ)
    (range_pair_integrable hg hu hc hk he hψ)
  rw [hz _ ha hb,hz _ hψ hp,add_zero] at ht
  exact ht.symm

end Glass
