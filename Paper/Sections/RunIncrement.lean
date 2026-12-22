import Paper.Sections.CompatIncrement
import Paper.Sections.FieldContinuous
import Paper.Sections.FieldLipschitz
import Paper.Sections.SourceSplit

/-! §§7.3,9.3. The increment is determined by the actual equations. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]

open scoped NNReal

variable {H₀ φ : ℝ → ℝ} {S : Finset κ} {F : MeshRun (Fin L) κ ν N n H}
    {y : ν → ℝ} {J : Finset (Fin L)} {O : Finset κ} {p : State} {t : ℝ}

theorem source_identity (x : ℝ)
    (he : matrixTime (runR F) t x + matrixSpace (runPhi F) t x =
      (∑ e, spaceRate F.P e t • baseDensity γ F H₀ S t e x) +
      ∑ l, F.a.labelDensity t x l • cutSlope γ F.a H₀ (meshWidth 0 N) t l)
    (hm : let Z := trialZ γ F.U t x
          Z * gasBracket (runR F t x) (runPhi F t x) * Z⁻¹ = -runMixSum γ F t x) :
    compatSource (trialZ γ F.U) (runR F) (runPhi F) t x = runSource γ F H₀ S t x := by
  dsimp only at hm
  rw [compatSource,he,mul_add,add_mul,hm,mul_add,add_mul]
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
    spatialColumn,runSource,trialZ,sub_eq_add_neg]

theorem run_increment {K : ℝ≥0} (hg : 1 < γ) (hH : 0 ≤ H) (hc : IsCutProfile H₀)
    (hb : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (hp : MeshPlan F.a F.d F.k F.P y J O φ (meshWidth 0 N))
    (hr : MeshGenerators γ F H₀ S)
    (ha : F.a.SmoothLabels) (hd : F.d.SmoothLabels) (hk : F.k.SmoothLabels)
    (hl : ∀ x, LipschitzOnWith K (fun s => trialZ γ F.U s x) (Icc 0 H))
    (hf : ∀ᵐ t ∂dx H, MassFlow F t) (hv : ∀ᵐ t ∂dx H, CenterFlow F t)
    (hm : ∀ t ∈ Icc 0 H, ∀ x, let Z := trialZ γ F.U t x
          Z * gasBracket (runR F t x) (runPhi F t x) * Z⁻¹ = -runMixSum γ F t x) :
    let E := compatError (trialZ γ F.U) (runPhi F)
    ∀ᵐ t ∂dx H, ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1,
      E t x - E t y = ∫ z in y..x, runSource γ F H₀ S t z := by
  intro E
  obtain ⟨L,hL⟩ := field_lipschitz hg hc hb hr ha hd hk
  have hi := compat_increment (Z := trialZ γ F.U) (R := runR F) (Φ := runPhi F) hH
    hb.spatial (fun _ _ _ => gasMatrix_isUnit _ _ _ _)
    (fun _ ht => slice_continuous F.a F.d F.k F.R ht) hl hL
  unfold dx at hi hf hv ⊢
  filter_upwards [hi,hf,hv,ae_restrict_mem measurableSet_Ioo] with t hinc hmt hvt ht
  have ht' := Ioo_subset_Icc_self ht
  have he := field_evolution hg hc hb hp hr ht hmt hvt
  have hct := continuous_time_field hg hc hb hp hr ht hmt hvt
  have hsp := (field_continuous (γ := γ) (F := F) hp ht' H₀ S).1
  have eq : compatSource (trialZ γ F.U) (runR F) (runPhi F) t = runSource γ F H₀ S t :=
    funext fun z => source_identity z (he z).2.2 (hm t ht' z)
  rw [← eq]
  exact hinc (fun z => (he z).1) hct (fun z => (he z).2.1) hsp

end Glass
