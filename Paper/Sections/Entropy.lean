import Paper.Sections.Tensor
import Paper.Sections.Monotone
import Paper.Sections.SpatialTest

/-! §3.2. The entropy is monotone at almost every material point for
each ordered pair of times, including both strong endpoints. -/
open MeasureTheory Set Filter
open scoped ContDiff
namespace Glass

theorem entropy_integrable {γ L T : ℝ} {U : Path}
    (hg : 1 < γ) (hu : Admissible γ L T U) (hc : TimeContinuous L T U)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (fun x => entropy γ (U t x)) (dx L) := by
  obtain ⟨K, hK, hphys, hval⟩ := hu.2.1
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
    ((entropy_smooth hg).continuousOn.mono hphys)
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have hm := (entropy_measurable γ).comp_aemeasurable (hc t ht).1.aemeasurable
  refine (integrable_const A).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hval t ht] with x hx using hA _ hx

theorem entropy_monotone {γ L T : ℝ} {U : Path} (hg : 1 < γ) (hT : 0 < T)
    (hu : Admissible γ L T U) (hc : TimeContinuous L T U)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    ∀ᵐ x ∂dx L, entropy γ (U s x) ≤ entropy γ (U t x) := by
  have h₁ := entropy_integrable hg hu hc hs
  have h₂ := entropy_integrable hg hu hc ht
  suffices h : ∀ᵐ x ∂dx L, 0 ≤ entropy γ (U t x) - entropy γ (U s x) from
    h.mono fun _ hx => sub_nonneg.mp hx
  apply spatial_test (h₂.sub h₁)
  intro ψ hp hpc hps hpn
  obtain ⟨B, hB⟩ := hpc.exists_bound_of_continuous hp.continuous
  have hb : ∀ᵐ x ∂dx L, ‖ψ x‖ ≤ B := Eventually.of_forall hB
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (h₂.mul_bdd hp.continuous.aestronglyMeasurable hb)
    (h₁.mul_bdd hp.continuous.aestronglyMeasurable hb), sub_nonneg]
  exact time_test_mono hT (moment_continuous hg hu hc hp.continuous hpc)
    (fun θ => tensor_test hg hu hc ψ θ hp hpc hps hpn) hs ht hst

end Glass
