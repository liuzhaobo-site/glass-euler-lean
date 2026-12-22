import EntropyRep12
import EntropyDual12

/-! Integrated and measure-valued forms of (3.10), with radii and
constants chosen before the space-time rectangle. -/
noncomputable section
open Set MeasureTheory Glass.New12
open scoped ENNReal
namespace Glass.EntropyLocal12

def RadonGain (γ : ℝ) (p : State) : Prop :=
  ∃ r C D : ℝ, 0 < r ∧ 0 < C ∧ 0 < D ∧
    ∀ L T ρ : ℝ, 0 < L → 0 < T → 0 < ρ → ρ ≤ r →
    ∀ U, Admissible γ L T U → Budget L T p ρ U →
    ∃ μ ν : Measure Plane,
      VariationMeasure L T (entField γ U) (1,0) μ ∧
      VariationMeasure L T (logP γ U) (0,1) ν ∧
      (∀ φ, IsTest L T φ → (∫ z, φ z ∂μ) =
        -(∫ z in strip L T, entropy γ (U z.1 z.2) * fderiv ℝ φ z (1,0))) ∧
      μ ≤ ENNReal.ofReal (C*ρ^2) • ν ∧
      ν univ ≤ ENNReal.ofReal (D*ρ*T) ∧
      totalVariation γ L T U ≤ ENNReal.ofReal (D*ρ*T) ∧
      (∫ x, entropy γ (U T x) - entropy γ (U 0 x) ∂dx L) ∈
        Icc 0 (C*ρ^2*(totalVariation γ L T U).toReal) ∧
      C*ρ^2*(totalVariation γ L T U).toReal ≤ C*D*T*ρ^3 ∧
      ∀ a b S R : ℝ, 0 ≤ a → 0 ≤ b → a+S ≤ T → b+R ≤ L → 0 < S → 0 < R →
        (∫ x in Ioo b (b+R), entropy γ (U (a+S) x)-entropy γ (U a x)) ∈
          Icc 0 (C*ρ^2*(ν (cropRect a b S R)).toReal)

theorem radon_of_local {γ : ℝ} {p : State} (hg : 1 < γ) (hp : Physical γ p)
    (localBound : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ LocalGain γ p r C) : RadonGain γ p := by
  obtain ⟨r,C,hr,hC,gain⟩ := localBound
  obtain ⟨r₀,D₀,hr₀,hD₀,mk⟩ := pressure_measure hg hp
  obtain ⟨r₁,D₁,hr₁,hD₁,time⟩ := pressure_variation_time hg hp
  have bound : EntropyBound γ := fun {_ _ _} hL hT hu hc _ hφ hb =>
    entropy_derivative_bound hg hL hT hu hc hφ hb
  let D := max D₀ D₁
  have hD : 0 < D := hD₀.trans_le (le_max_left _ _)
  refine ⟨min r (min r₀ r₁),C,D,by positivity,hC,hD,?_⟩
  intro L T ρ hL hT hρ hs U hu hb
  simp only [le_min_iff] at hs
  obtain ⟨μ,hm,_⟩ := entropy_measure hg bound hL hT hu hb.1
  obtain ⟨ν,hv,hv'⟩ := mk L T ρ hL hT hρ hs.2.1 U hu hb
  have htm : totalVariation γ L T U ≤ ENNReal.ofReal (D*ρ*T) := by
    refine (time L T ρ hT hρ hs.2.2 U hb).trans (ENNReal.ofReal_le_ofReal ?_)
    have := le_max_right D₀ D₁
    unfold D
    gcongr
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top htm
  refine ⟨μ,ν,hm,hv,fun _ h => entropy_rep hg hu hm h,
    measure_gain hg bound gain hC hρ hs.1 hu hb hm hv,
    hv'.trans (ENNReal.ofReal_le_ofReal ?_),htm,
    ⟨integral_nonneg_of_ae ?_,gain_of_slices gain hL hT hρ hs.1 hu hb hfin⟩,?_,?_⟩
  · have := le_max_left D₀ D₁
    unfold D
    gcongr
  · filter_upwards [entropy_monotone hg hT hu hb.1 (left_mem_Icc.mpr hT.le)
      (right_mem_Icc.mpr hT.le) hT.le] with x hx using sub_nonneg.mpr hx
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top htm
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C*ρ^2)).trans_eq (by ring)
  intro a b S R ha hx ht hl hS hR
  exact crop_dual_gain hg gain ha hx ht hl hS hR hρ hs.1 hu hb (pressure_rect hv ha hx ht hl)

end Glass.EntropyLocal12
