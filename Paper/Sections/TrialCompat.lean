import Paper.Sections.CompatLine
import Paper.Sections.TrialBrackets
import Paper.Sections.GeneratorLocal
import Paper.Sections.RunMatrixAC

/-! Equation (7.5) on actual trials. No initial ordering, hit identity,
fixed-point condition or lower bound on an individual mass is used. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Matrix.Norms.Operator NNReal Topology Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {H₀ : ℝ → ℝ}

theorem compatTrial (hg : 1 < γ) (hH : 0 ≤ H) (hc : IsCutProfile H₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {y : ν → ℝ} {J : Finset (Fin L)}
      {O S : Finset κ} {φ : ℝ → ℝ},
      F.Valid γ (reference γ) c b →
      MeshAssignments F.a F.d F.k F.P y J O φ (meshWidth 0 N) F.τ F.y →
      MeshGenerators γ F H₀ S → (∀ᵐ t ∂dx H, CenterFlow F t) →
      (∀ t ∈ Icc 0 H, (∀ l, 0 ≤ F.v t (la l)) ∧ ∀ i, F.v t (ld i) ≤ 0) →
      let Z := trialZ γ F.U
      let E := compatError Z (runPhi F)
      ∀ᵐ t ∂dx H, (∀ x, DifferentiableAt ℝ (fun s => Z s x) t ∧
          HasDerivAt (E t) (compatSource Z (runR F) (runPhi F) t x) x) ∧
        IntegrableOn (fun x => E t x * Z t x) (Ioo 0 1) ∧
        (∫ x in Ioo (0:ℝ) 1, E t x * Z t x) = 0 := by
  obtain ⟨α,hα,ha⟩ := trial_smooth_labels hg hH
  obtain ⟨β,hβ,hb⟩ := run_matrix_ac hg hH
  refine ⟨min α β,lt_min hα hβ,?_⟩
  intro b h c h' κ ν _ _ L N n F y J O S φ hv hp hr hf hs Z E
  obtain ⟨h₁,h₂,h₃⟩ := ha b ⟨h.1,h.2.trans (min_le_left _ _)⟩ c h' hv hp
  have hm := MeshGenerators.local_mix hg hc hv.motion hr h₁ h₂ h₃
  have hvar := hm.variation
    (fun t ht i => (bandsQ_spec F.a F.d F.k ht i).2.2)
    (fun t ht i => (bandsQ_spec F.a F.d F.k ht i).2.1)
  obtain ⟨⟨A,hl⟩,_⟩ := hb b ⟨h.1,h.2.trans (min_le_right _ _)⟩ c h' hv hs hvar
  obtain ⟨B,hk⟩ := field_lipschitz hg hc hv.motion hr h₁ h₂ h₃
  have hd := compat_line (Z := Z) (R := runR F) (Φ := runPhi F) hH hv.motion.spatial
    (fun _ _ _ => gasMatrix_isUnit _ _ _ _)
    (fun _ ht => slice_continuous F.a F.d F.k F.R ht) hl hk
  filter_upwards [hd,trial_field_regular hg hH hc hv hp hr hf,
    hv.motion.mean_zero hH hl] with t ht hreg hmean
  exact ⟨ht (fun x => (hreg.2.2 x).1) hreg.1 (fun x => (hreg.2.2 x).2),hmean⟩

end Glass

