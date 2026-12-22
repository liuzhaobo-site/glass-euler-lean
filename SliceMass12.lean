import UniformBV12

/-! Upper bound on the mass of the spatial variation by the integral
of individual spatial variations. No entropy estimate is used. -/
noncomputable section
open Set MeasureTheory Filter Real Glass.New12
open scoped ENNReal
namespace Glass.EntropyLocal12

theorem slice_mass {γ L T ρ D : ℝ} {U : Path} {ν : Measure Plane}
    (hL : 0 < L) (_hT : 0 < T) (hρ : 0 < ρ) (hD : 0 < D)
    (hu : Admissible γ L T U) (ht : TimeContinuous L T U)
    (hn : VariationMeasure L T (logP γ U) (0,1) ν)
    (hP : ∀ t ∈ Icc 0 T, PressureEstimate γ L ρ D (U t)) :
    ν univ ≤ totalVariation γ L T U := by
  have hf : totalVariation γ L T U ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (uniform_time hρ hD hP)
  obtain ⟨hi,heq⟩ := pressureTVAt_integral hu ht hf
  rw [hn.2.2 _ isOpen_univ]
  refine iSup_le fun ψ => (ENNReal.ofReal_le_iff_le_toReal hf).mpr ?_
  obtain ⟨φ,hφ,_,h₁⟩ := ψ
  change derivTest L T (logP γ U) (0,1) φ ≤ _
  rw [derivTest,← heq]
  have hv := derivTest_integrable (logP_integrable hu) hφ (0,1)
  rw [Measure.volume_eq_prod,strip] at hv ⊢
  rw [setIntegral_prod _ hv]
  rw [IntegrableOn,← Measure.prod_restrict] at hv
  refine (neg_le_abs _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply setIntegral_mono_on hv.integral_prod_left.norm hi measurableSet_Ioo
  intro t h
  let E := fun u => log (pressure γ u)
  have hc (i : Fin 3) : Measurable (fun u : State => u i) :=
    (EuclideanSpace.proj i : State →L[ℝ] ℝ).continuous.measurable
  have hm : Measurable E := ((measurable_const.div (hc 0)).mul
    ((hc 2).sub (((hc 1).pow_const 2).div_const 2))).log
  have he : ContinuousOn E {u | Physical γ u} :=
    ((pressure_smooth γ).log (fun _ h => h.2.ne')).continuousOn
  obtain ⟨hψ,hc',hs,hd⟩ := test_slice hφ t
  have hx := Ioo_subset_Icc_self h
  have hfin : pressureTVAt γ L U t ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hP t hx)
  simp only [Real.norm_eq_abs,← hd]
  refine test_variation hL (slice_integrable hu ht hm he hx) hψ hc' hs
    (fun x => h₁ (t,x)) ?_
  intro d h₀ hl
  rw [mul_comm,← ENNReal.ofReal_le_ofReal_iff (mul_nonneg h₀.le ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul h₀.le,ENNReal.ofReal_toReal hfin]
  exact scalar_translation h₀ hl (fun x => E (U t x))

end Glass.EntropyLocal12
