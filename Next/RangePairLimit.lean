import Paper.Sections.ResidualLimit

open Set Filter MeasureTheory
open scoped Topology
namespace Glass

/-- One subsequence works for every entropy pair and test. The measurable
extensions only replace the pair off the physical domain. -/
theorem range_pair_limit {γ L T : ℝ} {K : Set State} {V : ℕ → Path} {U : Path}
    (hg : 1 < γ) (hc : IsCompact K) (hk : K ⊆ {u | Physical γ u})
    (hv : ∀ n, StripMeasurable L T (V n)) (hu : StripMeasurable L T U)
    (hr : ∀ n, ∀ᵐ z ∂volume.restrict (strip L T), V n z.1 z.2 ∈ K)
    (hs : ∀ᵐ z ∂volume.restrict (strip L T), U z.1 z.2 ∈ K)
    (ht : ∀ t ∈ Icc 0 T, Tendsto (fun n => l1 L (V n t) (U t)) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ {E Q : State → ℝ}, EntropyPair γ E Q →
      ∀ {φ : Test}, IsTest L T φ →
      Tendsto (fun n => weak L T (V (σ n)) E Q φ) atTop (𝓝 (weak L T U E Q φ)) := by
  obtain ⟨σ,hσ,ha⟩ := residual_subseq hc hv hu hr hs ht
  refine ⟨σ,hσ,?_⟩
  intro E Q h φ hφ
  obtain ⟨G,hm,he⟩ := physical_measurable_extension hg h.1.continuousOn
  obtain ⟨J,hn,hq⟩ := physical_measurable_extension hg h.2.1.continuousOn
  have heq (A : Path) (hA : ∀ᵐ z ∂volume.restrict (strip L T), A z.1 z.2 ∈ K) :
      weak L T A G J φ = weak L T A E Q φ := by
    apply integral_congr_ae
    filter_upwards [hA] with z hz
    rw [he (hk hz),hq (hk hz)]
  have ht' := residual_pairing (V := V ∘ σ) hc (fun n => hv _) (fun n => hr _) ha
    ((h.1.continuousOn.congr he).mono hk) ((h.2.1.continuousOn.congr hq).mono hk) hm hn hφ
  rw [heq U hs] at ht'
  exact ht'.congr (fun n => heq _ (hr (σ n)))

end Glass
