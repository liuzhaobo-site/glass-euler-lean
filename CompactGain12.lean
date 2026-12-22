import UnitGain12
import UniformBV12

/-! Measure, rectangle, and ordinary integral versions of (3.10).
A single triple of constants works on the entire compact reference set. -/
noncomputable section
open Set MeasureTheory Filter Metric Real Glass.New12
open scoped ENNReal
namespace Glass.EntropyLocal12

def Sharp310 (γ L T ρ C D : ℝ) (U : Path) : Prop :=
  ∃ μ ν : Measure Plane,
    VariationMeasure L T (entField γ U) (1,0) μ ∧
    VariationMeasure L T (logP γ U) (0,1) ν ∧
    (∀ φ, IsTest L T φ → (∫ z, φ z ∂μ) =
      -(∫ z in strip L T, entropy γ (U z.1 z.2) * fderiv ℝ φ z (1,0))) ∧
    μ ≤ ENNReal.ofReal (C*ρ^2) • ν ∧ ν univ ≤ ENNReal.ofReal (D*ρ*T) ∧
    Integrable (fun t => (pressureTVAt γ L U t).toReal) (dx T) ∧
    (∫ x, entropy γ (U T x) - entropy γ (U 0 x) ∂dx L) ∈
      Icc 0 (C*ρ^2*(∫ t, (pressureTVAt γ L U t).toReal ∂dx T)) ∧
    C*ρ^2*(∫ t, (pressureTVAt γ L U t).toReal ∂dx T) ≤ C*D*T*ρ^3 ∧
    ∀ a b S R : ℝ, 0 ≤ a → 0 ≤ b → a+S ≤ T → b+R ≤ L → 0 < S → 0 < R →
      (∫ x in Ioo b (b+R), entropy γ (U (a+S) x)-entropy γ (U a x)) ∈
        Icc 0 (C*ρ^2*(ν (cropRect a b S R)).toReal)

theorem compact_gain {γ : ℝ} (hg : 1 < γ) {K : Set State} (hc : IsCompact K)
    (hk : K ⊆ {p | Physical γ p}) :
    ∃ r C D : ℝ, 0 < r ∧ 0 < C ∧ 0 < D ∧ ∀ p ∈ K,
      closedBall p r ⊆ {u | Physical γ u} ∧
      ∀ L T ρ : ℝ, 0 < L → 0 < T → 0 < ρ → ρ ≤ r →
      ∀ U, Admissible γ L T U → Budget L T p ρ U → Sharp310 γ L T ρ C D U := by
  obtain ⟨r,C,hr,hC,hg'⟩ := uniform_local_gain hg hc hk
  obtain ⟨r₀,D,hr₀,hD,hm⟩ := uniform_pressure hg hc hk
  have bound : EntropyBound γ := fun {_ _ _} hL hT hu hc _ hφ hb =>
    entropy_derivative_bound hg hL hT hu hc hφ hb
  refine ⟨min r r₀,C,D,by positivity,hC,hD,?_⟩
  intro p hp
  have gain := hg' p hp
  obtain ⟨hball,pr⟩ := hm p hp
  refine ⟨(closedBall_subset_closedBall (min_le_right _ _)).trans hball,?_⟩
  intro L T ρ hL hT hρ hs U hu hb
  obtain ⟨hs₁,hs₂⟩ := le_min_iff.mp hs
  have hp' t ht := pr L ρ hρ hs₂ (U t) (hb.2 t ht)
  obtain ⟨μ,hμ,_⟩ := entropy_measure hg bound hL hT hu hb.1
  obtain ⟨ν,hν,hν'⟩ := uniform_measure hL hT hρ hD hu hb.1 hp'
  have htm := uniform_time hρ hD hp'
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top htm
  obtain ⟨hi,he⟩ := pressureTVAt_integral hu hb.1 hfin
  unfold Sharp310
  rw [he]
  refine ⟨μ,ν,hμ,hν,fun _ h => entropy_rep hg hu hμ h,
    measure_gain hg bound gain hC hρ hs₁ hu hb hμ hν,hν',hi,
    ⟨integral_nonneg_of_ae ?_,gain_of_slices gain hL hT hρ hs₁ hu hb hfin⟩,?_,?_⟩
  · filter_upwards [entropy_monotone hg hT hu hb.1 (left_mem_Icc.mpr hT.le)
      (right_mem_Icc.mpr hT.le) hT.le] with x hx using sub_nonneg.mpr hx
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top htm
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C*ρ^2)).trans_eq (by ring)
  intro a b S R ha hx ht hl hS hR
  exact crop_dual_gain hg gain ha hx ht hl hS hR hρ hs₁ hu hb (pressure_rect hν ha hx ht hl)

end Glass.EntropyLocal12
