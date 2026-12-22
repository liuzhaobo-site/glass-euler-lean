import Paper.Sections.WaveSpeedCost
import Paper.Sections.WaveFlux
import Paper.Sections.DLeafSupport
import Paper.Sections.PrincipalCost
import Paper.Sections.RunSystem

/-! §9.3. Pointwise bounds for every current class from the trial system. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H t w γ b c : ℝ} {L N n : ℕ} {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {κ ν : Type} [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}

theorem wave_parameters {J V : ℝ} {p : State}
    (sys : TrialSystem γ H V J p F.U F.A (bandsQ F.a F.d F.k) F.v F.R)
    (hV : 2*V ≤ 1) (ht : t ∈ Icc 0 H) (H₀ : ℝ → ℝ) (w : ℝ) (l : Fin L) :
    waveMass F.a H₀ w t l ∈ Icc (0:ℝ) (2*V) ∧
    LabelField γ (shockField γ (-1) (waveMass F.a H₀ w t l)) ∧
    ∀ e, LabelField γ (F.R t e) := by
  let I := waveGroup F.a H₀ w t l
  let e : I ↪ Labels (Fin L) κ ν := ⟨fun i => la i,fun _ _ h =>
    Subtype.ext (Sum.inl.inj (Sum.inl.inj h))⟩
  have h := sys.submass ht (Finset.univ.map e)
  rw [Finset.sum_map] at h
  change (∑ i : I, ∫ x, F.a.labelDensity t x i) ∈ _ at h
  simp_rw [F.a.label_mass] at h
  have hm : waveMass F.a H₀ w t l ∈ Icc (0:ℝ) (2*V) := by
    rw [waveMass,group_class_mass]
    exact h
  refine ⟨hm,Or.inr ⟨-1,Or.inl rfl,_,Icc_subset_Icc_right hV hm,rfl⟩,?_⟩
  intro i
  rcases sys.label t ht i with ⟨hi,_⟩|⟨ε,hε,m,hmm,hi⟩
  · exact Or.inl hi
  exact Or.inr ⟨ε,hε,m,Icc_subset_Icc_right hV hmm,hi⟩

theorem wave_continuity (F : MeshRun (Fin L) κ ν N n H) (ht : t ∈ Icc 0 H) :
    Continuous (runR F t) ∧ Continuous (fun x =>
      bandDensity F.d.X F.d.m F.d.φ t x + bandDensity F.k.X F.k.m F.k.φ t x) := by
  constructor
  · exact continuous_finsetSum _ fun i _ =>
      (bandsQ_spec F.a F.d F.k ht i).1.smul continuous_const
  exact (continuous_finsetSum _ fun i _ => (F.d.label_spec ht i).1).add
    (continuous_finsetSum _ fun i _ => (F.k.label_spec ht i).1)

end Glass
