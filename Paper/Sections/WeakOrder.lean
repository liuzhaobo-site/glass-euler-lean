import Paper.Sections.PhysicalWeak
import Paper.Sections.Entropy
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Temporal order for the physical entropy prior to verification of the
other entropy inequalities. The argument uses only the scalar inequality,
the small ball, measurability and the strong time traces. -/
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
namespace Glass

variable {γ L T ρ : ℝ} {p : State} {U : Path}

private theorem entropy_integrable_ball {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → State}
    (hg : 1 < γ) (hk : closedBall p ρ ⊆ {u | Physical γ u})
    (hm : AEStronglyMeasurable f μ) (hf : ∀ᵐ x ∂μ, f x ∈ closedBall p ρ) :
    Integrable (fun x => entropy γ (f x)) μ := by
  obtain ⟨A,hA⟩ := (isCompact_closedBall p ρ).exists_bound_of_continuousOn
    ((entropy_smooth hg).continuousOn.mono hk)
  refine (integrable_const A).mono'
    ((entropy_measurable γ).comp_aemeasurable hm.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [hf] with x hx using hA _ hx

private theorem weak_order_tensor
    (hi : IntegrableOn (fun z : ℝ × ℝ => entropy γ (U z.1 z.2)) (strip L T))
    (hw : PhysicalWeak γ L T U) {ψ θ : ℝ → ℝ}
    (hp : ContDiff ℝ ∞ ψ) (hpc : HasCompactSupport ψ)
    (hps : tsupport ψ ⊆ Ioo 0 L) (hpn : ∀ x, 0 ≤ ψ x)
    (ht : ContDiff ℝ ∞ θ) (htc : HasCompactSupport θ)
    (hts : tsupport θ ⊆ Ioo 0 T) (htn : ∀ t, 0 ≤ θ t) :
    (∫ t in Ioo (0 : ℝ) T, (∫ x, entropy γ (U t x) * ψ x ∂dx L) * deriv θ t) ≤ 0 := by
  let φ : Test := fun z => θ z.1 * ψ z.2
  have hs : tsupport φ ⊆ tsupport θ ×ˢ tsupport ψ := by
    apply closure_minimal _ ((isClosed_tsupport θ).prod (isClosed_tsupport ψ))
    intro z hz
    exact ⟨subset_closure (show θ z.1 ≠ 0 from left_ne_zero_of_mul hz),
      subset_closure (show ψ z.2 ≠ 0 from right_ne_zero_of_mul hz)⟩
  have hφ : IsTest L T φ :=
    ⟨(ht.comp contDiff_fst).mul (hp.comp contDiff_snd),
      (htc.prod hpc).of_isClosed_subset (isClosed_tsupport _) hs,
      hs.trans (Set.prod_mono hts hps)⟩
  have hd (z : ℝ × ℝ) : fderiv ℝ φ z (1,0) = ψ z.2 * deriv θ z.1 := by
    have h₁ := (ht.differentiable (by simp) z.1).hasFDerivAt.comp z hasFDerivAt_fst
    have h₂ := (hp.differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd
    change fderiv ℝ ((θ ∘ Prod.fst) * (ψ ∘ Prod.snd)) z (1,0) = _
    rw [(h₁.mul h₂).fderiv]
    simp
  obtain ⟨B,hB⟩ := hpc.exists_bound_of_continuous hp.continuous
  have ht' := ht.continuous_deriv (by simp)
  obtain ⟨D,hD⟩ := htc.deriv.exists_bound_of_continuous ht'
  have hi' : IntegrableOn (fun z => entropy γ (U z.1 z.2) * ψ z.2 * deriv θ z.1)
      (strip L T) := by
    unfold IntegrableOn at hi ⊢
    exact (hi.mul_bdd (hp.continuous.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => hB z.2)).mul_bdd
        (ht'.comp continuous_fst).aestronglyMeasurable (Eventually.of_forall fun z => hD z.1)
  have h := hw.2 φ hφ (fun z => mul_nonneg (htn _) (hpn _))
  simp only [weak, hd, zero_mul, add_zero, ← mul_assoc] at h
  rw [Measure.volume_eq_prod, strip] at h hi'
  rw [setIntegral_prod _ hi'] at h
  simpa only [dx, integral_mul_const] using h

theorem weak_order (hg : 1 < γ) (hT : 0 < T) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Budget L T p ρ U)
    (hm : StripMeasurable L T U) (hw : PhysicalWeak γ L T U)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    ∀ᵐ x ∂dx L, entropy γ (U s x) ≤ entropy γ (U t x) := by
  have hv (r : ℝ) (hr' : r ∈ Icc 0 T) : ∀ᵐ x ∂dx L, U r x ∈ closedBall p ρ := by
    simpa only [mem_closedBall, dist_eq_norm] using near_ae hr.le (hb.2 r hr')
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have : IsFiniteMeasure (volume.restrict (strip L T)) := by
    rw [Measure.volume_eq_prod, strip, ← Measure.prod_restrict]
    infer_instance
  have hi (r : ℝ) (hr' : r ∈ Icc 0 T) : Integrable (fun x => entropy γ (U r x)) (dx L) :=
    entropy_integrable_ball hg hk (hb.1 r hr').1.aestronglyMeasurable (hv r hr')
  have hi' := entropy_integrable_ball hg hk hm (strip_ball hr hm hb.2)
  suffices h : ∀ᵐ x ∂dx L, 0 ≤ entropy γ (U t x) - entropy γ (U s x) from
    h.mono fun _ hx => sub_nonneg.mp hx
  apply spatial_test ((hi t ht).sub (hi s hs))
  intro ψ hp hpc hps hpn
  obtain ⟨B,hB⟩ := hpc.exists_bound_of_continuous hp.continuous
  have hψ (r : ℝ) (hr' : r ∈ Icc 0 T) :
      Integrable (fun x => entropy γ (U r x) * ψ x) (dx L) :=
    (hi r hr').mul_bdd hp.continuous.aestronglyMeasurable (Eventually.of_forall hB)
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (hψ t ht) (hψ s hs), sub_nonneg]
  have hc : ContinuousOn (fun r => ∫ x, entropy γ (U r x) * ψ x ∂dx L) (Icc 0 T) := by
    have hd : ContDiffOn ℝ 1 (entropy γ) {u | Physical γ u} :=
      (entropy_smooth hg).of_le (by decide)
    obtain ⟨C,hC⟩ := ((hd.locallyLipschitzOn (physical_convex hg)).mono
      hk).exists_lipschitzOnWith_of_compact (isCompact_closedBall p ρ)
    intro a ha
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun r => (C : ℝ) * B * l1 L (U r) (U a))
    · filter_upwards [self_mem_nhdsWithin] with r hrr
      rw [← integral_sub (hψ r hrr) (hψ a ha), l1, ← integral_const_mul]
      apply (norm_integral_le_integral_norm _).trans
      refine integral_mono_ae ((hψ r hrr).sub (hψ a ha)).norm
        ((((hb.1 r hrr).1.sub (hb.1 a ha).1).norm).const_mul _) ?_
      filter_upwards [hv r hrr,hv a ha] with x hx hy
      change ‖entropy γ (U r x) * ψ x - entropy γ (U a x) * ψ x‖ ≤ _
      rw [← sub_mul, norm_mul, mul_right_comm (C : ℝ)]
      exact mul_le_mul (hC.norm_sub_le hx hy) (hB x) (norm_nonneg _) (by positivity)
    · simpa only [mul_zero] using (hb.1 a ha).2.const_mul ((C : ℝ) * B)
  exact time_test_mono hT hc
    (fun _ => weak_order_tensor hi' hw hp hpc hps hpn) hs ht hst

end Glass
