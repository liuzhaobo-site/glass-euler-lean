import Paper.Sections.SmoothRuns

/-! §7.3 and §9.3. Pass the uniform Lipschitz bound through the spatial
mean. The differentiability set of the clamped family is measurable,
so the exceptional times need not be common to all vertical lines. -/
open Set MeasureTheory Filter
open scoped Matrix.Norms.Operator NNReal Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H : ℝ} {J : ℝ≥0}

theorem matrix_mean_deriv_ae {Z : ℝ → ℝ → GasMatrix}
    (hH : 0 ≤ H) (hc : ∀ s ∈ Icc 0 H, Continuous (Z s))
    (hl : ∀ x, LipschitzOnWith J (fun t => Z t x) (Icc 0 H)) :
    ∀ᵐ s ∂dx H, IntegrableOn (matrixTime Z s) (Ioo 0 1) ∧
      HasDerivAt (fun t => ∫ x in Ioo (0:ℝ) 1, Z t x)
        (∫ x in Ioo (0:ℝ) 1, matrixTime Z s x) s := by
  let f := fun x t : ℝ => Z (projIcc 0 H hH t) x
  have hf : Continuous (Function.uncurry f) := by
    have hz : ContinuousOn (Function.uncurry Z) (Icc 0 H ×ˢ (univ : Set ℝ)) :=
      continuousOn_prod_of_continuousOn_lipschitzOnWith _ J
        (fun s hs => (hc s hs).continuousOn) (fun x _ => hl x)
    let g : ℝ × ℝ → ℝ × ℝ := fun z => (projIcc 0 H hH z.2,z.1)
    have hg : Continuous g :=
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)).prodMk continuous_fst
    exact hz.comp_continuous hg fun z => ⟨(projIcc 0 H hH z.2).2,mem_univ _⟩
  have he (s : ℝ) (hs : s ∈ Ioo 0 H) (x : ℝ) :
      f x =ᶠ[𝓝 s] (fun t => Z t x) := by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
    unfold f
    rw [projIcc_of_mem hH ht]
  have hm : ∀ᵐ s ∂dx H, ∀ᵐ x ∂dx 1, DifferentiableAt ℝ (f x) s := by
    have : IsFiniteMeasure (dx H) := by unfold dx; infer_instance
    have : IsFiniteMeasure (dx 1) := by unfold dx; infer_instance
    refine (Measure.ae_ae_comm (μ := dx 1) (ν := dx H)
      (p := fun x s => DifferentiableAt ℝ (f x) s)
      (measurableSet_of_differentiableAt_with_param ℝ hf)).mp ?_
    refine ae_of_all _ fun x => ?_
    have h : AbsolutelyContinuousOnInterval (fun t => Z t x) 0 H := by
      apply LipschitzOnWith.absolutelyContinuousOnInterval (K := J)
      rw [uIcc_of_le hH]
      exact hl x
    unfold dx
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae h.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with s hs hd
    rw [uIcc_of_le hH] at hd
    exact (hd (Ioo_subset_Icc_self hs)).congr_of_eventuallyEq (he s hs x)
  unfold dx at hm ⊢
  filter_upwards [hm,ae_restrict_mem measurableSet_Ioo] with s hd hs
  have hn := Icc_mem_nhds hs.1 hs.2
  apply hasDerivAt_integral_of_dominated_loc_of_lip (F := Z) (F' := matrixTime Z s)
    (bound := fun _ => (J : ℝ)) hn
  · filter_upwards [hn] with t ht using (hc t ht).aestronglyMeasurable
  · exact (hc s (Ioo_subset_Icc_self hs)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · have hh := (stronglyMeasurable_deriv_with_param hf).comp_measurable
      (measurable_id.prodMk (measurable_const (a := s)))
    exact hh.aestronglyMeasurable.congr (ae_of_all _ fun x => (he s hs x).deriv_eq)
  · simpa only [Real.nnabs_coe,dx] using (ae_of_all (dx 1) hl)
  · exact integrable_const _
  · exact hd.mono fun x hx => (hx.congr_of_eventuallyEq (he s hs x).symm).hasDerivAt

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {γ : ℝ}
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {p : State} {U : Path} {A : ℝ → GasMatrix} {v m : ℝ → Labels ι κ ν → ℝ}
    {R : ℝ → Labels ι κ ν → GasMatrix}

theorem BookMotion.mean_zero (hm : BookMotion a d k γ p U A v m R)
    (hH : 0 ≤ H)
    (hl : ∀ x, LipschitzOnWith J (fun t => trialZ γ U t x) (Icc 0 H)) :
    let Z := trialZ γ U
    let Φ := trialPhi (bandsQ a d k) v R
    ∀ᵐ s ∂dx H, IntegrableOn (fun x => compatError Z Φ s x * Z s x) (Ioo 0 1) ∧
      (∫ x in Ioo (0:ℝ) 1, compatError Z Φ s x * Z s x) = 0 := by
  intro Z Φ
  have hc (s : ℝ) (hs : s ∈ Icc 0 H) : Continuous (Z s) :=
    continuous_iff_continuousAt.mpr fun x => (hm.spatial s hs x).continuousAt
  have hd := matrix_mean_deriv_ae hH hc hl
  unfold dx at hd ⊢
  filter_upwards [hd,ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hm.evolution] with s hs hmem he
  have hs' := Ioo_subset_Icc_self hmem
  have hu (x) : IsUnit (Z s x) := gasMatrix_isUnit _ _ _ _
  have hp : Continuous (Φ s) := continuous_finsetSum _ fun i _ =>
    (continuous_const.mul (bandsQ_spec a d k hs' i).1).smul continuous_const
  have hi : IntegrableOn (fun x => Z s x * Φ s x) (Ioo (0:ℝ) 1) :=
    ((hc s hs').mul hp).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have ha : HasDerivAt A (∫ x in Ioo (0:ℝ) 1, matrixTime Z s x) s := by
    apply hs.2.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hmem.1 hmem.2] with t ht using (hm.mean t ht).symm
  constructor
  · refine (hs.1.add hi).integrable.congr (ae_of_all _ fun x => ?_)
    change matrixTime Z s x + Z s x * Φ s x = compatError Z Φ s x * Z s x
    rw [compatError,mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hu x)),
      mul_one]
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at he
  exact compat_mean (ae_of_all _ hu) hs.1 hi (ha.deriv.symm.trans he)

end Glass
