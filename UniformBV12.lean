import Integral310
import Mathlib.Topology.MetricSpace.Thickening

/-! A compact set of reference states admits one physical enlargement
and one log-pressure variation bound, for all lengths and time horizons. -/
noncomputable section
open Set MeasureTheory Filter Metric Real Glass.New12
open scoped ENNReal
namespace Glass.EntropyLocal12
variable {γ L T ρ D : ℝ} {U : Path} {K : Set State}

def PressureEstimate (γ L ρ D : ℝ) (f : Profile) : Prop :=
  scalarTV L (fun x => log (pressure γ (f x))) ≤ ENNReal.ofReal (D*ρ)

theorem uniform_pressure (hg : 1 < γ) (hc : IsCompact K)
    (hk : K ⊆ {u | Physical γ u}) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ p ∈ K,
      closedBall p r ⊆ {u | Physical γ u} ∧
      ∀ L ρ : ℝ, 0 < ρ → ρ ≤ r → ∀ f : Profile, Near L p ρ f → PressureEstimate γ L ρ C f := by
  obtain ⟨r,hr,hball⟩ := hc.exists_cthickening_subset_open (physical_open hg) hk
  let q : State → ℝ := fun u => log (pressure γ u)
  have hq : ContDiffOn ℝ 1 q {u | Physical γ u} :=
    ((pressure_smooth γ).log (fun _ h => h.2.ne')).of_le (by decide)
  obtain ⟨J,hJ⟩ := ((hq.locallyLipschitzOn (physical_convex hg)).mono hball).exists_lipschitzOnWith_of_compact
    hc.cthickening
  refine ⟨r,2*((J:ℝ)+1),hr,by positivity,?_⟩
  intro p hp
  refine ⟨(closedBall_subset_cthickening hp r).trans hball,?_⟩
  intro L ρ hρ hρr f hf
  obtain ⟨g,he,a,ha,ha',hnear,hvar⟩ := near_rep hρ hρ hf
  have hg' : MapsTo g (Ioo 0 L) (closedBall p r) := fun x _ =>
    mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hnear x).trans (ha'.trans hρr))
  have h := (hJ.mono (closedBall_subset_cthickening hp r)).comp_eVariationOn_le hg'
  have hsub : (fun x => log (pressure γ (f x))) =ᵐ[dx L] q ∘ g := by
    filter_upwards [he] with x hx
    exact congrArg q hx
  refine (iInf_le (fun g : {g : ℝ → ℝ // (fun x => log (pressure γ (f x))) =ᵐ[dx L] g} =>
    eVariationOn g.val (Ioo 0 L)) ⟨q ∘ g,hsub⟩).trans (h.trans ?_)
  refine (mul_le_mul_right hvar _).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul J.coe_nonneg]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_nonneg J.coe_nonneg ha]

theorem uniform_measure (hL : 0 < L) (hT : 0 < T) (hρ : 0 < ρ) (hD : 0 < D)
    (hu : Admissible γ L T U) (ht : TimeContinuous L T U)
    (hbound : ∀ t ∈ Icc 0 T, PressureEstimate γ L ρ D (U t)) :
    ∃ ν, VariationMeasure L T (logP γ U) (0,1) ν ∧ ν univ ≤ ENNReal.ofReal (D*ρ*T) := by
  refine variation_exists (logP_integrable hu) ?_
  intro φ hφ h₁
  let E := fun u => log (pressure γ u)
  have hc (i : Fin 3) : Measurable (fun u : State => u i) :=
    (EuclideanSpace.proj i : State →L[ℝ] ℝ).continuous.measurable
  have hm : Measurable E := ((measurable_const.div (hc 0)).mul
    ((hc 2).sub (((hc 1).pow_const 2).div_const 2))).log
  have he : ContinuousOn E {u | Physical γ u} :=
    ((pressure_smooth γ).log (fun _ h => h.2.ne')).continuousOn
  refine (neg_le_abs _).trans (spatial_deriv_bound hu ht hL hT hφ h₁ hm he ?_)
  intro t ht d hd hl
  rw [mul_comm,← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ d*(D*ρ)),
    ENNReal.ofReal_mul hd.le]
  exact (scalar_translation hd hl (fun x => E (U t x))).trans
    (mul_le_mul_right (hbound t ht) _)


theorem uniform_time (hρ : 0 < ρ) (hD : 0 < D)
    (hbound : ∀ t ∈ Icc 0 T, PressureEstimate γ L ρ D (U t)) :
    totalVariation γ L T U ≤ ENNReal.ofReal (D*ρ*T) := by
  have hz : ∀ᵐ t ∂dx T, pressureTVAt γ L U t ≤ ENNReal.ofReal (D*ρ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hbound t (Ioo_subset_Icc_self ht)
  refine (lintegral_mono_ae hz).trans_eq ?_
  rw [lintegral_const,dx,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ D*ρ)]

end Glass.EntropyLocal12
