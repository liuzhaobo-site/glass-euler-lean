import Conserved12

/-! Pass a one-sided lower bound through time integration. No
pointwise limit of the positive part of the rate is needed. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff
namespace Glass.JumpSign12

theorem lower_integral {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → ℝ → ℝ} {a B : ℝ}
    (hi : ∀ᶠ h : ℝ in 𝓝[>] 0, Integrable (f h) μ)
    (hb : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᵐ t ∂μ, ‖f h t‖ ≤ B)
    (hn : ∀ᵐ t ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0, -ε ≤ f h t)
    (ht : Tendsto (fun h => ∫ t, f h t ∂μ) (𝓝[>] 0) (𝓝 a)) : 0 ≤ a := by
  let F := fun h t => min (f h t) 0
  have hm : ∀ᶠ h : ℝ in 𝓝[>] 0, AEStronglyMeasurable (F h) μ := by
    filter_upwards [hi] with h hh using
      (hh.aemeasurable.min aemeasurable_const).aestronglyMeasurable
  have hB : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᵐ t ∂μ, ‖F h t‖ ≤ B := by
    filter_upwards [hb] with h hh
    filter_upwards [hh] with t hx
    rcases le_total (f h t) 0 with he | he
    · simpa only [F,min_eq_left he] using hx
    · simpa only [F,min_eq_right he,norm_zero] using (norm_nonneg _).trans hx
  have hZ : ∀ᵐ t ∂μ, Tendsto (fun h => F h t) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [hn] with t hx
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hx (ε/2) (by positivity)] with h hh
    rw [Real.dist_eq,sub_zero,abs_lt]
    exact ⟨lt_min (by linarith) (by linarith),lt_of_le_of_lt (min_le_right _ _) hε⟩
  have hlim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (f := fun _ => (0 : ℝ)) (fun _ => B) hm hB (integrable_const _) hZ
  rw [integral_zero] at hlim
  apply le_of_tendsto_of_tendsto hlim ht
  filter_upwards [hi,hm,hB] with h hh hm' hB'
  exact integral_mono ((integrable_const _).mono' hm' hB') hh (fun t => min_le_left _ _)

theorem support_right {L : ℝ} {ψ : ℝ → ℝ} (hL : 0 < L)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ioo 0 L) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, tsupport ψ ⊆ Ioo 0 (L-h) := by
  obtain ⟨a,ha,hm⟩ := (hc.insert 0).exists_isGreatest (insert_nonempty _ _)
  have ha' : a < L := by
    rcases ha with rfl | ha
    · exact hL
    exact (hs ha).2
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ha')] with h hh
  intro x hx
  exact ⟨(hs hx).1,lt_of_le_of_lt (hm (mem_insert_of_mem _ hx)) (by linarith [hh.2])⟩

theorem meanValue_tendsto {γ L ρ : ℝ} {p : State} {f : Profile} {ψ : ℝ → ℝ}
    (hg : 1 < γ) (hL : 0 < L) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hf : Near L p ρ f)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ioo 0 L)
    (hψb : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun h => ∫ x, ψ x * entropy γ (rightMean h f x) ∂dx (L-h))
      (𝓝[>] 0) (𝓝 (∫ x, ψ x * entropy γ (f x) ∂dx L)) := by
  obtain ⟨B,_,he⟩ := mean_trace_error hg hk
  have hb : Tendsto (fun h : ℝ => B*h*ρ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).const_mul B).mul_const ρ)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [Ioo_mem_nhdsGT hL,support_right hL hc hs] with h hh hh'
  rw [norm_sub_rev,Real.norm_eq_abs]
  exact he L ρ h hr le_rfl hh.1 hh.2 f hf ψ hψ hh' hψb

end Glass.JumpSign12
