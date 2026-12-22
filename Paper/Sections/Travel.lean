import Paper.Sections.Endpoints
import Paper.Sections.RelativeFlux
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

open Set MeasureTheory Filter
open scoped ENNReal
namespace Glass

variable {γ L T ρ : ℝ} {p : State}

theorem near_ae {f : Profile} (hr : 0 ≤ ρ) (hf : Near L p ρ f) :
    ∀ᵐ x ∂dx L, ‖f x - p‖ ≤ ρ := by
  have hs : eLpNorm (fun x => f x - p) ∞ (dx L) ≤ ENNReal.ofReal ρ :=
    le_trans (le_add_right le_rfl) hf.2
  rw [eLpNorm_exponent_top (f := fun x => f x - p) (hf.1.aestronglyMeasurable.sub aestronglyMeasurable_const)] at hs
  filter_upwards [enorm_ae_le_eLpNormEssSup (fun x => f x - p) (dx L)] with x hx
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hx.trans hs)
  simpa [ENNReal.toReal_ofReal hr] using h

/-- The speed bound is selected before the length, time, state and trajectory. -/
theorem local_cone_speed (hg : 1 < γ) (hp : Physical γ p) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ u : State, ‖u-p‖ ≤ r →
    ∀ L T ρ : ℝ, 0 ≤ ρ → ρ ≤ r → ∀ U, Budget L T p ρ U →
    ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L,
      |relativeFlux γ u (U t x)| ≤ C * relativeEntropy γ u (U t x) := by
  obtain ⟨r,hr,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((physical_open hg).mem_nhds hp)
  obtain ⟨C,hC,hb⟩ := relativeFlux_bound hg (isCompact_closedBall p r) hK
  refine ⟨r,C,hr,hC,?_⟩
  intro u hu L T ρ hρ hρr U hU t ht
  filter_upwards [near_ae hρ (hU.2 t ht)] with x hx
  exact hb u (by rwa [Metric.mem_closedBall, dist_eq_norm]) _
    (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hx.trans hρr)

theorem cone_constant_exclusion {a b C : ℝ} {u v : State} {f : Profile}
    (ha : 0 ≤ a) (hb : b ≤ L) (hC : 0 < C) (hT : 0 < T)
    (hne : u ≠ v) (hf : SliceEq L f (const v))
    (hcone : ∀ᵐ x ∂dx L, x ∈ Ioo (a+C*T) (b-C*T) → f x = u) :
    (b-a)/(2*C) ≤ T := by
  rw [div_le_iff₀ (by positivity)]
  by_contra! h
  have hct := mul_pos hC hT
  have hμ : volume (Ioo (a+C*T) (b-C*T)) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hi : Ioo (a+C*T) (b-C*T) ⊆ Ioo 0 L := Ioo_subset_Ioo (by linarith) (by linarith)
  have he : ∀ᵐ x ∂volume.restrict (Ioo (a+C*T) (b-C*T)), f x = v ∧
      (x ∈ Ioo (a+C*T) (b-C*T) → f x = u) :=
    Filter.Eventually.filter_mono (ae_mono (Measure.restrict_mono hi le_rfl)) (hf.and hcone)
  obtain ⟨x,hx,hv,hu⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hμ he
  exact hne ((hu hx).symm.trans hv)

end Glass
