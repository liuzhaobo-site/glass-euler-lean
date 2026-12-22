import Paper.Sections.FieldEvolution
import Paper.Sections.SmoothRuns

/-! §9.3. From the compatibility and transport terms to the actual
distributional residual of the reverse-time state. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Matrix.Norms.Operator NNReal
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ}

theorem BookMotion.state_continuous {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {p : State} {U : Path} {A : ℝ → GasMatrix} {v m : ℝ → Labels ι κ ν → ℝ}
    {R : ℝ → Labels ι κ ν → GasMatrix} {J : ℝ≥0}
    (hm : BookMotion a d k γ p U A v m R) (hg : 1 < γ)
    (hl : ∀ x, LipschitzOnWith J (fun t => trialZ γ U t x) (Icc 0 H)) :
    ContinuousOn (Function.uncurry U) (Icc 0 H ×ˢ Icc (0:ℝ) 1) := by
  let K := Icc 0 H ×ˢ Icc (0:ℝ) 1
  let Z := Function.uncurry (trialZ γ U)
  have hz : ContinuousOn Z K := continuousOn_prod_of_continuousOn_lipschitzOnWith _ J
    (fun t ht x _ => (hm.spatial t ht x).continuousAt.continuousWithinAt) (fun x _ => hl x)
  have hu : ContinuousOn (stateMatrixInverse γ ∘ Z) K := by
    intro z h
    exact (stateMatrixInverse_smooth γ (Z := Z z) (Real.exp_pos _).ne'
      (Real.exp_pos _).ne').continuousAt.comp_continuousWithinAt (hz z h)
  exact hu.congr fun z h => (stateMatrixInverse_left hg (hm.physical _ h.1 _)).symm

local instance strongPairMeasure : MeasurableSpace GasMatrix := borel GasMatrix
local instance strongPairBorel : BorelSpace GasMatrix := ⟨rfl⟩

theorem strong_pair (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H},
      F.Valid γ (reference γ) c b → F.Observables γ →
      (∀ t ∈ Icc 0 H, (∀ l, 0 ≤ F.v t (la l)) ∧ ∀ i, F.v t (ld i) ≤ 0) →
      LocalMix H (bandsQ F.a F.d F.k) F.R →
      ∀ i : Fin 3, ∀ ψ : Test, UnitTest 1 H ψ →
      |weak 1 H F.U (fun u => u i) (fun u => -(flux γ u i)) ψ| ≤
        C * (∫ z in strip 1 H, ‖compatError (trialZ γ F.U) (runPhi F) z.1 z.2‖) +
        |∫ z in strip 1 H, trialTransport γ F.U (bandsQ F.a F.d F.k) F.v F.R z i * ψ z| := by
  obtain ⟨r,C,hr,hC,hweak⟩ := trial_weak_bound hg hH (reference γ)
  obtain ⟨η,hη,hsmall⟩ := trial_matrix_small hg hH (reference γ) hr
  obtain ⟨δ,_,hδ,_,hsys⟩ := run_system hg hH
  obtain ⟨α,hα,hac⟩ := run_matrix_ac hg hH
  refine ⟨min α (min δ (η/11)),C,by positivity,hC,?_⟩
  intro b hb c hc κ ν _ _ L N n F hv ho hsign hl i ψ hψ
  obtain ⟨hbα,hb'⟩ := le_min_iff.mp hb.2
  obtain ⟨hbδ,hbη⟩ := le_min_iff.mp hb'
  have sys := (hsys b ⟨hb.1,hbδ⟩ c hc hv hsign).1
  have hnear := hsmall (11*b) ⟨mul_nonneg (by norm_num) hb.1.le,by linarith only [hbη]⟩ sys
  have hvar := hl.variation (fun t ht l => (sys.density t ht l).2.2)
    (fun t ht l => (sys.density t ht l).2.1)
  obtain ⟨⟨J,hJ⟩,ha⟩ := hac b ⟨hb.1,hbα⟩ c hc hv hsign hvar
  have hu := hv.motion.state_continuous hg hJ
  have hvel (l) : AEStronglyMeasurable (fun t => F.v t l) (dx H) :=
    (ho.vel l).aestronglyMeasurable
  have hfield (l) : AEStronglyMeasurable (fun t => F.R t l) (dx H) :=
    (ho.field l).aestronglyMeasurable
  have he := hv.motion.compat_integrable hg hH hvel hfield hu hJ
  have hpair := (hv.motion.run_integrable hg hH hvel hfield hu he).2.1 i
  let K := Icc 0 H ×ˢ Icc (0:ℝ) 1
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub : strip 1 H ⊆ K := fun _ h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  let l : State →L[ℝ] ℝ := EuclideanSpace.proj i
  have hU := (l.continuous.comp_continuousOn hu).integrableOn_compact (μ := volume) hk
  have hf : ContinuousOn (flux γ ∘ Function.uncurry F.U) K :=
    (flux_smooth γ).continuousOn.comp hu fun z h => hv.motion.physical _ h.1 _
  have hF := (l.continuous.comp_continuousOn hf).integrableOn_compact (μ := volume) hk
  have hz : ∀ᵐ z ∂volume.restrict (strip 1 H),
      ‖trialZ γ F.U z.1 z.2 - stateMatrix γ (reference γ)‖ ≤ r :=
    ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo) fun z h =>
      hnear z.1 (hsub h).1 z.2
  have h := hweak sys (Eventually.of_forall ha) hz he i (hU.mono_set hsub) (hF.mono_set hsub)
    hpair.1 hpair.2.1 hpair.2.2 ψ 1 hψ.1 hψ.2.1
  rw [one_mul] at h
  exact h

end Glass
