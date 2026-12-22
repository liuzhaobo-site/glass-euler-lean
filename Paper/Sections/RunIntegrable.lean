import Paper.Sections.RunCompact

/-! §9.3. Pairings on the open strip at a fixed precision. Continuity
of the reconstructed matrix makes the time derivative measurable.
Its L¹ control comes from the compatibility estimate. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H γ : ℝ}
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {p : State} {U : Path} {A : ℝ → GasMatrix} {v m : ℝ → Labels ι κ ν → ℝ}
    {R : ℝ → Labels ι κ ν → GasMatrix}

theorem time_measurable_on_strip {Z : ℝ → ℝ → GasMatrix} (hH : 0 ≤ H)
    (hz : ContinuousOn (Function.uncurry Z) (Icc 0 H ×ˢ Icc (0:ℝ) 1)) :
    AEStronglyMeasurable (Function.uncurry (matrixTime Z)) (volume.restrict (strip 1 H)) := by
  let f := fun x t : ℝ => Z (projIcc 0 H hH t) (projIcc 0 1 zero_le_one x)
  have hf : Continuous (Function.uncurry f) := by
    let g : ℝ × ℝ → ℝ × ℝ := fun z =>
      (projIcc 0 H hH z.2,projIcc 0 1 zero_le_one z.1)
    have hc : Continuous g := (continuous_subtype_val.comp
      (continuous_projIcc.comp continuous_snd)).prodMk (continuous_subtype_val.comp
      (continuous_projIcc.comp continuous_fst))
    exact hz.comp_continuous hc fun _ => ⟨(projIcc 0 H hH _).2,(projIcc 0 1 zero_le_one _).2⟩
  have hd := (stronglyMeasurable_deriv_with_param hf).comp_measurable measurable_swap
  refine hd.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet (strip 1 H) from
    measurableSet_Ioo.prod measurableSet_Ioo)] with z hz'
  change deriv (f z.2) z.1 = deriv (fun t => Z t z.2) z.1
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioo_mem_nhds hz'.1.1 hz'.1.2] with t ht
  unfold f
  rw [projIcc_of_mem hH (Ioo_subset_Icc_self ht),
    projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hz'.2)]

private theorem run_chart_integrable {Z B : ℝ × ℝ → GasMatrix}
    (hz : ContinuousOn Z (Icc 0 H ×ˢ Icc (0:ℝ) 1)) (G : GasMatrix → State)
    (hd : ∀ z ∈ Icc 0 H ×ˢ Icc (0:ℝ) 1, ContDiffAt ℝ 1 G (Z z))
    (hi : IntegrableOn B (strip 1 H)) :
    IntegrableOn (fun z => fderiv ℝ G (Z z) (B z)) (strip 1 H) := by
  have hs : MeasurableSet (strip 1 H) := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : strip 1 H ⊆ Icc 0 H ×ˢ Icc (0:ℝ) 1 :=
    fun _ h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  have hf : ContinuousOn (fun z => fderiv ℝ G (Z z)) (Icc 0 H ×ˢ Icc (0:ℝ) 1) :=
    fun z h => ((hd z h).continuousAt_fderiv one_ne_zero).comp_continuousWithinAt (hz z h)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf
  have he : Continuous (fun p : (GasMatrix →L[ℝ] State) × GasMatrix => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  refine (hi.norm.const_mul C).mono' (he.comp_aestronglyMeasurable
    (((hf.mono hsub).aestronglyMeasurable hs).prodMk hi.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem hs] with z h
  exact ((fderiv ℝ G (Z z)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hC z (hsub h)) (norm_nonneg _))

private theorem run_transport_expand {σ : Type} [Fintype σ] (q c : σ → ℝ) (R : σ → GasMatrix)
    {Z : GasMatrix} {G P : GasMatrix → State}
    (hg : DifferentiableAt ℝ G Z) (hp : DifferentiableAt ℝ P Z) :
    (∑ i, q i • fderiv ℝ (fun M => G M + c i • P M) Z (Z * R i)) =
      fderiv ℝ G Z (Z * mixR q R) + fderiv ℝ P Z (Z * mixPhi q c R) := by
  have hsum (l : σ) : fderiv ℝ (fun M => G M + c l • P M) Z =
      fderiv ℝ G Z + c l • fderiv ℝ P Z :=
    (hg.hasFDerivAt.add (hp.hasFDerivAt.const_smul (c l))).fderiv
  simp only [hsum,mixPhi,mixR,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,
    add_apply,smul_apply,smul_add,smul_smul,Finset.sum_add_distrib,mul_comm (c _) (q _)]

theorem BookMotion.run_integrable (hm : BookMotion a d k γ p U A v m R)
    (hg : 1 < γ) (hH : 0 ≤ H)
    (hv : ∀ l, AEStronglyMeasurable (fun t => v t l) (dx H))
    (hR : ∀ l, AEStronglyMeasurable (fun t => R t l) (dx H))
    (hu : ContinuousOn (Function.uncurry U) (Icc 0 H ×ˢ Icc (0:ℝ) 1))
    (he : IntegrableOn (fun z => ‖compatError (trialZ γ U)
      (trialPhi (bandsQ a d k) v R) z.1 z.2‖) (strip 1 H)) :
    StripMeasurable 1 H U ∧ TrialPairings γ H U (bandsQ a d k) v R ∧
      IntegrableOn (fun z => ‖trialPhi (bandsQ a d k) v R z.1 z.2‖) (strip 1 H) := by
  let q := bandsQ a d k
  let Z := Function.uncurry (trialZ γ U)
  let Φ := Function.uncurry (trialPhi q v R)
  let E := Function.uncurry (compatError (trialZ γ U) (trialPhi q v R))
  let D := fun z : ℝ × ℝ => mixR (fun l => q z.1 l z.2) (R z.1)
  let P := stateMatrixInverse γ
  let G := flux γ ∘ P
  let K := Icc 0 H ×ˢ Icc (0:ℝ) 1
  have hs : MeasurableSet (strip 1 H) := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : strip 1 H ⊆ K := fun _ h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  have hz : ContinuousOn Z K := hm.matrix_continuousOn hg hu
  have hp (z) (_ : z ∈ K) : ContDiffAt ℝ 1 P (Z z) :=
    (stateMatrixInverse_smooth γ (Z := Z z) (Real.exp_pos _).ne'
      (Real.exp_pos _).ne').of_le (by simp)
  have hf (z) (h : z ∈ K) : ContDiffAt ℝ 1 G (Z z) := by
    have hphys : Physical γ (P (Z z)) := gasState_physical hg _ _ _
    exact (((flux_smooth γ).contDiffAt ((physical_open hg).mem_nhds hphys)).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp _ (hp z h)
  obtain ⟨hi,hj⟩ := hm.mix_integrable hg hv hR
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hz
  have hZm : AEStronglyMeasurable Z (volume.restrict (strip 1 H)) := (hz.mono hsub).aestronglyMeasurable hs
  have hZb : ∀ᵐ z ∂volume.restrict (strip 1 H), ‖Z z‖ ≤ C :=
    ae_restrict_of_forall_mem hs fun z h => hC z (hsub h)
  have hD : IntegrableOn (fun z => Z z * D z) (strip 1 H) := hi.integrable.bdd_mul hZm hZb
  have hΦ : IntegrableOn (fun z => Z z * Φ z) (strip 1 H) := hj.integrable.bdd_mul hZm hZb
  have hE : IntegrableOn (fun z => E z * Z z) (strip 1 H) := by
    have hm' : AEStronglyMeasurable (fun z => E z * Z z) (volume.restrict (strip 1 H)) := by
      refine ((time_measurable_on_strip hH hz).add hΦ.aestronglyMeasurable).congr
        (Eventually.of_forall fun z => ?_)
      have hi' : IsUnit (Z z) := gasMatrix_isUnit _ _ _ _
      change matrixTime (trialZ γ U) z.1 z.2 + Z z * Φ z =
        (matrixTime (trialZ γ U) z.1 z.2 + Z z * Φ z) * (Z z)⁻¹ * Z z
      rw [mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hi'),mul_one]
    refine (he.integrable.mul_const C).mono' hm' ?_
    filter_upwards [hZb] with z hz'
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hz' (norm_nonneg _))
  have hG := run_chart_integrable hz G hf hD
  have hT : IntegrableOn (trialTransport γ U q v R) (strip 1 H) := by
    refine (hG.add (run_chart_integrable hz P hp hΦ)).integrable.congr ?_
    filter_upwards [ae_restrict_mem hs] with z h
    exact (run_transport_expand (fun l => q z.1 l z.2) (v z.1) (R z.1)
      ((hf z (hsub h)).differentiableAt one_ne_zero)
      ((hp z (hsub h)).differentiableAt one_ne_zero)).symm
  have hdef : IntegrableOn (trialDefect γ U q v R) (strip 1 H) :=
    (run_chart_integrable hz P hp hE).sub hT
  refine ⟨(hu.mono hsub).aestronglyMeasurable hs,?_,hj.norm⟩
  intro i
  let l : State →L[ℝ] ℝ := EuclideanSpace.proj i
  refine ⟨l.integrable_comp hdef,?_,l.integrable_comp hT⟩
  refine (l.integrable_comp hG).congr ?_
  filter_upwards [ae_restrict_mem hs] with z h
  have ht := (hsub h).1
  have h₁ : HasDerivAt (trialZ γ U z.1) (Z z * D z) z.2 := hm.spatial _ ht _
  have h₂ := ((hf z (hsub h)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt z.2 h₁
  have h₃ := l.hasFDerivAt.comp_hasDerivAt z.2 h₂
  have hfun : l ∘ G ∘ (trialZ γ U z.1) = fun y => flux γ (U z.1 y) i := by
    funext y
    simp only [Function.comp_apply,G,P,trialZ,stateMatrixInverse_left hg (hm.physical _ ht y)]
    rfl
  rw [hfun] at h₃
  exact h₃.deriv.symm

end Glass
