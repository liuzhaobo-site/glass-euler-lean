import Paper.Sections.TrialRun
import Paper.Sections.TransportEstimate

/-! §9.3. At a fixed precision the coefficients of the spatial and velocity
fields are integrable on the strip. No smallness of the mass is needed. -/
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

omit [Fintype ι] in
theorem TrialBand.label_continuousOn {j : SpeedBand} (F : TrialBand ι j H) (l : ι) :
    ContinuousOn (fun z : ℝ × ℝ => F.labelDensity z.1 z.2 l)
      (Icc 0 H ×ˢ Icc (0:ℝ) 1) := by
  have hs : MapsTo Prod.fst (Icc 0 H ×ˢ Icc (0:ℝ) 1) (Icc 0 H) := fun _ h => h.1
  exact ((F.cont l).comp continuousOn_fst hs).mul ((F.shape l).comp_continuousOn
    (continuousOn_snd.sub ((F.lip l).continuousOn.comp continuousOn_fst hs)))

omit [Fintype ι] [Fintype κ] [Fintype ν] in
theorem bandsQ_continuousOn (a : TrialBand ι .a H) (d : TrialBand κ .d H)
    (k : TrialBand ν .k H) (l : Labels ι κ ν) :
    ContinuousOn (fun z : ℝ × ℝ => bandsQ a d k z.1 l z.2)
      (Icc 0 H ×ˢ Icc (0:ℝ) 1) := by
  rcases l with (l|i)|r
  · exact a.label_continuousOn l
  · exact d.label_continuousOn i
  · exact k.label_continuousOn r

theorem BookMotion.matrix_continuousOn (hm : BookMotion a d k γ p U A v m R)
    (hg : 1 < γ) (hu : ContinuousOn (Function.uncurry U) (Icc 0 H ×ˢ Icc (0:ℝ) 1)) :
    ContinuousOn (Function.uncurry (trialZ γ U)) (Icc 0 H ×ˢ Icc (0:ℝ) 1) := by
  have hp : MapsTo (Function.uncurry U) (Icc 0 H ×ˢ Icc (0:ℝ) 1) {u | Physical γ u} :=
    fun z h => hm.physical z.1 h.1 z.2
  have hq := ((pressure_smooth γ).continuousOn.comp hu hp).log
    (fun z h => (hm.physical z.1 h.1 z.2).2.ne')
  have hs := (entropy_smooth hg).continuousOn.comp hu hp
  have hw := (continuousOn_const.mul hq : ContinuousOn
    (fun z => alpha γ * Real.log (pressure γ (U z.1 z.2))) (Icc 0 H ×ˢ Icc (0:ℝ) 1))
  have hh := (hw.add (continuousOn_const.mul hs : ContinuousOn
    (fun z => beta γ * entropy γ (U z.1 z.2)) (Icc 0 H ×ˢ Icc (0:ℝ) 1))).rexp
  have hv := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).continuous.comp_continuousOn hu
  have htri : Continuous (fun z : ℝ × ℝ × ℝ => triGroup z.1 z.2.1 z.2.2) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [triGroup] <;> fun_prop
  exact htri.comp_continuousOn (hh.prodMk ((continuousOn_const.mul hv).prodMk hs.rexp))

theorem BookMotion.generator_integrable (hm : BookMotion a d k γ p U A v m R)
    (hg : 1 < γ) (l : Labels ι κ ν)
    (hR : AEStronglyMeasurable (fun t => R t l) (dx H)) :
    IntegrableOn (fun z => R z.1 l) (strip 1 H) := by
  have hb : ∃ C : ℝ, ∀ t ∈ Icc 0 H, ‖R t l‖ ≤ C := by
    rcases l with (l|i)|r
    · obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := a.total H)).exists_bound_of_continuousOn
        (shockField_smooth hg (-1)).continuous.continuousOn
      refine ⟨C,fun t ht => ?_⟩
      obtain ⟨ht',he⟩ := hm.left t ht l
      change ‖R t (la l)‖ ≤ C
      rw [he]
      exact hC _ (Icc_subset_Icc_right (a.before_total ht) ht')
    · obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := d.total H)).exists_bound_of_continuousOn
        (shockField_smooth hg 1).continuous.continuousOn
      refine ⟨C,fun t ht => ?_⟩
      obtain ⟨ht',he⟩ := hm.right t ht i
      change ‖R t (ld i)‖ ≤ C
      rw [he]
      exact hC _ (Icc_subset_Icc_right (d.before_total ht) ht')
    · exact ⟨‖gasGenerator γ 0 (-1) 0‖,fun t ht => le_of_eq (congrArg _ (hm.fixed t ht r).1)⟩
  obtain ⟨C,hC⟩ := hb
  have : IsFiniteMeasure (dx H) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx 1) := by unfold dx; infer_instance
  have hi : Integrable (fun t => R t l) (dx H) :=
    Integrable.of_bound hR C (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
      hC t (Ioo_subset_Icc_self ht))
  rw [IntegrableOn,Measure.volume_eq_prod,strip,← Measure.prod_restrict]
  exact hi.comp_fst (dx 1)

theorem BookMotion.mix_integrable (hm : BookMotion a d k γ p U A v m R)
    (hg : 1 < γ) 
    (hv : ∀ l, AEStronglyMeasurable (fun t => v t l) (dx H))
    (hR : ∀ l, AEStronglyMeasurable (fun t => R t l) (dx H)) :
    IntegrableOn (fun z => mixR (fun l => bandsQ a d k z.1 l z.2) (R z.1)) (strip 1 H) ∧
    IntegrableOn (Function.uncurry (trialPhi (bandsQ a d k) v R)) (strip 1 H) := by
  have hs : MeasurableSet (strip 1 H) := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : strip 1 H ⊆ Icc 0 H ×ˢ Icc (0:ℝ) 1 :=
    fun _ h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  have hi (l : Labels ι κ ν) : IntegrableOn
      (fun z => bandsQ a d k z.1 l z.2 • R z.1 l) (strip 1 H) := by
    have hq := bandsQ_continuousOn a d k l
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hq
    exact (hm.generator_integrable hg l (hR l)).integrable.bdd_smul C
      ((hq.mono hsub).aestronglyMeasurable hs)
      (ae_restrict_of_forall_mem hs fun z hz => hC z (hsub hz))
  refine ⟨integrable_finsetSum _ fun l _ => hi l,?_⟩
  unfold Function.uncurry trialPhi mixPhi
  refine integrable_finsetSum _ fun l _ => ?_
  have hm' : AEStronglyMeasurable (fun z : ℝ × ℝ => v z.1 l) (volume.restrict (strip 1 H)) := by
    rw [Measure.volume_eq_prod,strip,← Measure.prod_restrict]
    exact (hv l).comp_fst
  have hb : ∀ᵐ z ∂volume.restrict (strip 1 H), ‖v z.1 l‖ ≤ 2 :=
    ae_restrict_of_forall_mem hs fun z hz => by
      rw [Real.norm_eq_abs]
      exact hm.speed _ (hsub hz).1 l
  simp_rw [← smul_smul]
  exact (hi l).integrable.bdd_smul 2 hm' hb

end Glass
