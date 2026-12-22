import Paper.Sections.ApproxCompact
import Paper.Sections.WeakClosed

/-! §9. Passage to a weak limit with vanishing residuals. No entropy
admissibility is assumed for the approximate solutions. -/
open Filter Set MeasureTheory Metric
open scoped Topology ContDiff
namespace Glass

variable {γ L T C ρ : ℝ} {U : Path} {V : ℕ → Path} {K : Set State} {p : State}

def StripMeasurable (L T : ℝ) (U : Path) :=
  AEStronglyMeasurable (fun z : ℝ × ℝ => U z.1 z.2) (volume.restrict (strip L T))

theorem residual_subseq (hc : IsCompact K)
    (hv : ∀ n, StripMeasurable L T (V n)) (hu : StripMeasurable L T U)
    (hr : ∀ n, ∀ᵐ z ∂volume.restrict (strip L T), V n z.1 z.2 ∈ K)
    (hs : ∀ᵐ z ∂volume.restrict (strip L T), U z.1 z.2 ∈ K)
    (ht : ∀ t ∈ Icc 0 T, Tendsto (fun n => l1 L (V n t) (U t)) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ z ∂volume.restrict (strip L T),
      Tendsto (fun n => V (σ n) z.1 z.2) atTop (𝓝 (U z.1 z.2)) := by
  have he : volume.restrict (strip L T) = (dx T).prod (dx L) := by
    rw [Measure.volume_eq_prod, strip, dx, dx, ← Measure.prod_restrict]
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx T) := by unfold dx; infer_instance
  have : IsFiniteMeasure (volume.restrict (strip L T)) := by rw [he]; infer_instance
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  let F := fun (n : ℕ) (z : ℝ × ℝ) => V n z.1 z.2 - U z.1 z.2
  have hF (n : ℕ) : IntegrableOn (F n) (strip L T) := by
    refine (integrable_const (B+B)).mono' ((hv n).sub hu) ?_
    filter_upwards [hr n,hs] with z hz hz'
    exact (norm_sub_le _ _).trans (add_le_add (hB _ hz) (hB _ hz'))
  apply strip_ae_subsequence hF
  have hi (n : ℕ) : Integrable (F n) ((dx T).prod (dx L)) := by rw [←he];exact hF n
  have hb (n : ℕ) : ∀ᵐ t ∂dx T, ‖∫ x, ‖F n (t,x)‖ ∂dx L‖ ≤ ∫ _x, (B+B) ∂dx L := by
    have hz := (hr n).and hs
    rw [he] at hz
    filter_upwards [Measure.ae_ae_of_ae_prod hz,(hi n).prod_right_ae] with t hh h'
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    apply integral_mono_ae h'.norm (integrable_const _)
    filter_upwards [hh] with x hx
    exact (norm_sub_le _ _).trans (add_le_add (hB _ hx.1) (hB _ hx.2))
  have hh : Tendsto (fun n => ∫ t, ∫ x, ‖F n (t,x)‖ ∂dx L ∂dx T) atTop
      (𝓝 (∫ _t, (0:ℝ) ∂dx T)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ∫ _x, (B+B) ∂dx L)
      (fun n => (hi n).norm.aestronglyMeasurable.integral_prod_right') (integrable_const _) hb
    exact ae_restrict_of_forall_mem measurableSet_Ioo (fun t ht' =>
      ht t (Ioo_subset_Icc_self ht'))
  rw [integral_zero] at hh
  rw [he]
  exact hh.congr (fun n => (integral_prod _ (hi n).norm).symm)

theorem residual_pairing (hc : IsCompact K)
    (hv : ∀ n, StripMeasurable L T (V n))
    (hr : ∀ n, ∀ᵐ z ∂volume.restrict (strip L T), V n z.1 z.2 ∈ K)
    (ht : ∀ᵐ z ∂volume.restrict (strip L T),
      Tendsto (fun n => V n z.1 z.2) atTop (𝓝 (U z.1 z.2)))
    {E Q : State → ℝ} (he : ContinuousOn E K) (hq : ContinuousOn Q K)
    (hm : Measurable E) (hn : Measurable Q) {φ : Test} (hφ : IsTest L T φ) :
    Tendsto (fun n => weak L T (V n) E Q φ) atTop (𝓝 (weak L T U E Q φ)) := by
  have : IsFiniteMeasure (volume.restrict (strip L T)) := by
    rw [Measure.volume_eq_prod, strip, ← Measure.prod_restrict]
    infer_instance
  have hd (v : ℝ × ℝ) : Continuous (fun z => fderiv ℝ φ z v) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn he
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hq
  obtain ⟨C,hC⟩ := (hφ.2.1.fderiv_apply ℝ (1,0)).exists_bound_of_continuous (hd (1,0))
  obtain ⟨D,hD⟩ := (hφ.2.1.fderiv_apply ℝ (0,1)).exists_bound_of_continuous (hd (0,1))
  unfold weak
  apply tendsto_integral_of_dominated_convergence (fun _ => A*C + B*D) _ (integrable_const _)
  · intro n
    filter_upwards [hr n] with z hz
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    exact add_le_add
      (mul_le_mul (hA _ hz) (hC z) (norm_nonneg _) ((norm_nonneg _).trans (hA _ hz)))
      (mul_le_mul (hB _ hz) (hD z) (norm_nonneg _) ((norm_nonneg _).trans (hB _ hz)))
  · filter_upwards [ht, ae_all_iff.mpr hr] with z hz hz'
    have h := hc.isClosed.mem_of_tendsto hz (Eventually.of_forall hz')
    have hw := tendsto_nhdsWithin_iff.mpr ⟨hz,Eventually.of_forall hz'⟩
    exact (((he _ h).tendsto.comp hw).mul_const _).add (((hq _ h).tendsto.comp hw).mul_const _)
  · intro n
    have h : AEStronglyMeasurable (fun z : ℝ × ℝ => V n z.1 z.2)
        (volume.restrict (strip L T)) := hv n
    exact ((hm.comp_aemeasurable h.aemeasurable).aestronglyMeasurable.mul
      (hd (1,0)).aestronglyMeasurable).add
        ((hn.comp_aemeasurable h.aemeasurable).aestronglyMeasurable.mul
          (hd (0,1)).aestronglyMeasurable)

/-- The sign is in reverse time. Conservation uses −F, and the distributional
inequality is S_s ≤ 0. This is not yet the full entropy-pair condition. -/
def ReverseWeak (γ L T : ℝ) (U : Path) : Prop :=
  (∀ i : Fin 3, ∀ φ : Test, IsTest L T φ →
    weak L T U (fun u => u i) (fun u => -(flux γ u i)) φ = 0) ∧
  (∀ φ : Test, IsTest L T φ → (∀ z, 0 ≤ φ z) →
    0 ≤ weak L T U (entropy γ) (fun _ => 0) φ)

theorem reverse_weak_of_limit (hg : 1 < γ) (hc : IsCompact K) (hk : K ⊆ {u | Physical γ u})
    (hv : ∀ n, StripMeasurable L T (V n)) (hu : StripMeasurable L T U)
    (hr : ∀ n, ∀ᵐ z ∂volume.restrict (strip L T), V n z.1 z.2 ∈ K)
    (hs : ∀ᵐ z ∂volume.restrict (strip L T), U z.1 z.2 ∈ K)
    (ht : ∀ t ∈ Icc 0 T, Tendsto (fun n => l1 L (V n t) (U t)) atTop (𝓝 0))
    (hw : ∀ i : Fin 3, ∀ φ : Test, IsTest L T φ →
      Tendsto (fun n => weak L T (V n) (fun u => u i) (fun u => -(flux γ u i)) φ) atTop (𝓝 0))
    (he : ∀ φ : Test, IsTest L T φ → (∀ z, 0 ≤ φ z) →
      ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ n, e n ≤ weak L T (V n) (entropy γ) (fun _ => 0) φ) :
    ReverseWeak γ L T U := by
  obtain ⟨σ,hσ,ha⟩ := residual_subseq hc hv hu hr hs ht
  have hlim {E Q : State → ℝ} := residual_pairing (E := E) (Q := Q)
    (V := V ∘ σ) hc (fun n => hv _) (fun n => hr _) ha
  constructor
  · intro i φ hp
    have h : Continuous (fun u : State => u i) :=
      (EuclideanSpace.proj i : State →L[ℝ] ℝ).continuous
    have hf : ContinuousOn (fun u => -(flux γ u i)) K :=
      (h.comp_continuousOn ((flux_smooth γ).continuousOn.mono hk)).neg
    exact tendsto_nhds_unique (hlim h.continuousOn hf h.measurable
      (h.measurable.comp (flux_measurable γ)).neg hp) ((hw i φ hp).comp hσ.tendsto_atTop)
  · intro φ hp hn
    obtain ⟨e,he₁,he₂⟩ := he φ hp hn
    exact le_of_tendsto_of_tendsto (he₁.comp hσ.tendsto_atTop)
      (hlim ((entropy_smooth hg).continuousOn.mono hk)
        (continuousOn_const (c := (0:ℝ))) (entropy_measurable γ) measurable_const hp)
      (Eventually.of_forall fun n => he₂ (σ n))

end Glass
