import Paper.Sections.Attach
import Paper.Sections.WeakClosed

/-! §6.2. Transfer of the pressure, velocity and entropy matching from the
approximants to the two L¹ traces, without bounds on the matching constants. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Glass

variable {L γ : ℝ} {F G : ℕ → Profile} {f g : Profile}

theorem trace_subsequence (hi : ∀ n, Integrable (F n) (dx L))
    (hf : Integrable f (dx L)) (ht : Tendsto (fun n => l1 L (F n) f) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂dx L, Tendsto (fun n => F (σ n) x) atTop (𝓝 (f x)) := by
  have h : TendstoInMeasure (dx L) F atTop f := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)
    have h' := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at h'
    apply h'.congr'
    filter_upwards with n
    exact (ofReal_integral_norm_eq_lintegral_enorm ((hi n).sub hf)).trans
      (eLpNorm_one_eq_lintegral_enorm ((hi n).sub hf).aestronglyMeasurable).symm
  exact h.exists_seq_tendsto_ae

theorem contact_closed_ae (hg : 1 < γ) (hL : 0 < L)
    (hf : ∀ᵐ x ∂dx L, Physical γ (f x)) (hg' : ∀ᵐ x ∂dx L, Physical γ (g x))
    (ht : ∀ᵐ x ∂dx L, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (ht' : ∀ᵐ x ∂dx L, Tendsto (fun n => G n x) atTop (𝓝 (g x)))
    (h : ∀ n, ContactMatch γ L (F n) (G n)) : ContactMatch γ L f g := by
  choose P Q v w d hh using h
  let good (x : ℝ) :=
    Tendsto P atTop (𝓝 (pressure γ (f x))) ∧ Tendsto Q atTop (𝓝 (pressure γ (g x))) ∧
    Tendsto v atTop (𝓝 (f x 1)) ∧ Tendsto w atTop (𝓝 (g x 1)) ∧
    Tendsto d atTop (𝓝 (entropy γ (f x) - entropy γ (g x)))
  have H : ∀ᵐ x ∂dx L, good x := by
    filter_upwards [hf,hg',ht,ht',ae_all_iff.mpr hh] with x hx hy hx' hy' ha
    have h₁ := (physical_open hg).mem_nhds (show f x ∈ {u | Physical γ u} from hx)
    have h₂ := (physical_open hg).mem_nhds (show g x ∈ {u | Physical γ u} from hy)
    have ev : Continuous (fun p : State => p 1) := (EuclideanSpace.proj 1 : State →L[ℝ] ℝ).continuous
    refine ⟨?_,?_,?_,?_,?_⟩
    · exact (((pressure_smooth γ).continuousOn.continuousAt h₁).tendsto.comp hx').congr
        (fun n => (ha n).1)
    · exact (((pressure_smooth γ).continuousOn.continuousAt h₂).tendsto.comp hy').congr
        (fun n => (ha n).2.1)
    · exact (ev.continuousAt.tendsto.comp hx').congr (fun n => (ha n).2.2.1)
    · exact (ev.continuousAt.tendsto.comp hy').congr (fun n => (ha n).2.2.2.1)
    · exact ((((entropy_smooth hg).continuousOn.continuousAt h₁).tendsto.comp hx').sub
        (((entropy_smooth hg).continuousOn.continuousAt h₂).tendsto.comp hy')).congr
          (fun n => (ha n).2.2.2.2)
  have hμ : dx L univ ≠ 0 := by
    rw [dx, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hL).ne'
  obtain ⟨x,_,a,b,c,e,j⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hμ (ae_restrict_of_ae H)
  refine ⟨pressure γ (f x),pressure γ (g x),f x 1,g x 1,entropy γ (f x) - entropy γ (g x),?_⟩
  filter_upwards [H] with y hy
  exact ⟨tendsto_nhds_unique hy.1 a,tendsto_nhds_unique hy.2.1 b,
    tendsto_nhds_unique hy.2.2.1 c,tendsto_nhds_unique hy.2.2.2.1 e,
    tendsto_nhds_unique hy.2.2.2.2 j⟩

theorem contact_closed (hg : 1 < γ) (hL : 0 < L)
    (hf : ∀ᵐ x ∂dx L, Physical γ (f x)) (hg' : ∀ᵐ x ∂dx L, Physical γ (g x))
    (hi : ∀ n, Integrable (F n) (dx L)) (hj : ∀ n, Integrable (G n) (dx L))
    (h₁ : Integrable f (dx L)) (h₂ : Integrable g (dx L))
    (ht : Tendsto (fun n => l1 L (F n) f) atTop (𝓝 0))
    (ht' : Tendsto (fun n => l1 L (G n) g) atTop (𝓝 0))
    (h : ∀ n, ContactMatch γ L (F n) (G n)) : ContactMatch γ L f g := by
  obtain ⟨σ,hσ,hx⟩ := trace_subsequence hi h₁ ht
  obtain ⟨τ,hτ,hy⟩ := trace_subsequence (F := G ∘ σ) (fun n => hj (σ n)) h₂
    (ht'.comp hσ.tendsto_atTop)
  refine contact_closed_ae (F := F ∘ σ ∘ τ) (G := G ∘ σ ∘ τ) hg hL hf hg' ?_ hy
    (fun n => h _)
  filter_upwards [hx] with x hh
  exact hh.comp hτ.tendsto_atTop

end Glass
