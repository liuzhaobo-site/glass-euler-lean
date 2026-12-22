import Paper.Sections.LabelChange
import Paper.Sections.CompatibilityBudget
import Paper.Sections.CellConstruction

/-! §9.3. A family of trials indexed by the actual compact slot domain.
The remaining transport estimate is imposed only at fixed points. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false


variable {γ H b c : ℝ} {H₀ φ : ℝ → ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]

def TransportResidual (γ M c b : ℝ) (F : MeshRun (Fin L) κ ν N n H) : Prop :=
  ∀ i : Fin 3, ∀ ψ : Test, UnitTest 1 H ψ →
    |∫ z in strip 1 H, trialTransport γ F.U (bandsQ F.a F.d F.k) F.v F.R z i * ψ z| ≤
      M * trialError c b n N

def Dynamics (γ : ℝ) (H₀ φ : ℝ → ℝ) (J : Finset (Fin L)) (tag : CellTag (Fin L) N n)
    (W : Weights N c b) (F : MeshRun (Fin L) κ ν N n H) : Prop :=
  ∃ (r : Fin (10*N) ≃ ν) (i : Fin (n+1) → Fin (10*N) → κ) (y : ν → ℝ)
    (O S : Finset κ) (w : ℕ → Fin (10*N) → ℝ),
    MeshSchedule J tag W F r i y O S φ ∧ MeshRows γ F H₀ r tag i S ∧
    RealCosts F H₀ φ i w ∧ SharedSpeed F.a H₀ (meshWidth 0 N) ∧ PrincipalMotion γ F S ∧
    F.Observables γ ∧ (∀ t ∈ Icc 0 H,
      (∀ l, F.v t (la l) ∈ Icc (1/2:ℝ) 3) ∧ ∀ i, F.v t (ld i) ≤ 0) ∧
    MeshGenerators γ F H₀ S ∧ MeshGaps F H₀ S ∧ ∀ᵐ t ∂dx H, CenterFlow F t

def SortedTrial (γ M : ℝ) (H₀ φ : ℝ → ℝ)
    (J : Finset (Fin L)) (tag : CellTag (Fin L) N n) (W : Weights N c b)
    (F : MeshRun (Fin L) κ ν N n H) : Prop :=
  ∃ (σ : Equiv.Perm (Fin L)) (G : MeshRun (Fin L) κ ν N n H)
    (I : Finset (Fin L)) (τ : CellTag (Fin L) N n) (z : Slot I (n+1) (Fin (10*N))),
    Relabelled G F σ ∧ (∀ l, l ∈ I ↔ σ l ∈ J) ∧ (∀ j u, σ (τ j u) = tag j u) ∧
    G.Valid γ (reference γ) c b ∧ G.Seeded I z τ ∧ G.update I c b = z ∧
    Dynamics γ H₀ φ I τ W G ∧ TransportResidual γ M c b G

def DynamicRuns (γ H c b M : ℝ) (H₀ φ : ℝ → ℝ) (n N : ℕ) : Prop :=
  ∃ (L : ℕ) (κ ν : Type) (_i₂ : Fintype κ) (_i₃ : Fintype ν)
    (J : Finset (Fin L)) (tag : CellTag (Fin L) N n)
    (F : MeshInput N n J H c b → MeshRun (Fin L) κ ν N n H),
    TrialRun.Regular F J ∧ (∀ x, (F x).Valid γ (reference γ) c b) ∧
    (∀ x, FirstPass γ J tag x.1 (F x)) ∧ (∀ x, (F x).Seeded J x.2.val tag) ∧
    ContinuousOn (fun z : MeshInput N n J H c b × ℝ × ℝ => (F z.1).U z.2.1 z.2.2)
      (univ ×ˢ Icc 0 H ×ˢ Icc 0 1) ∧ ∀ x, SlotFixed F x → SortedTrial γ M H₀ φ J tag x.1 (F x)

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

theorem smooth_of_dynamics (hg : 1 < γ) (hH : 512 ≤ H) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) :
    ∃ ε c₁ K : ℝ, 0 < ε ∧ 0 < c₁ ∧ 0 < K ∧
    ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) c₁, ∀ n : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ M : ℝ, DynamicRuns γ H c b M H₀ φ n N → SmoothRuns γ H c b (max K M) n N := by
  have hH' : 0 ≤ H := by linarith
  obtain ⟨ε,c₁,K,hε,hc₁,hK,hr⟩ := compatibility_budget hg hH hc hφ
  obtain ⟨η,hη,ha⟩ := balance_smooth hg hH'
  refine ⟨min ε (min η (1/11)),min c₁ 1,K,by positivity,by positivity,hK,?_⟩
  intro b hb c hc' n
  obtain ⟨he,h'⟩ := le_min_iff.mp hb.2
  obtain ⟨hη',hb'⟩ := le_min_iff.mp h'
  obtain ⟨hc₁',hc₂⟩ := le_min_iff.mp hc'.2
  filter_upwards [eventually_gt_atTop 0,hr b ⟨hb.1,he⟩ c ⟨hc'.1,hc₁'⟩ n] with N hN hs
  rintro M ⟨L,κ,ν,i₂,i₃,J,tag,F,hreg,hv,hm,hi,hu,ht⟩
  refine ⟨Fin L,κ,ν,inferInstance,i₂,i₃,J,tag,F,hreg,hv,hm,hi,hu,?_⟩
  intro x hx
  obtain ⟨σ,G,I,τ,z,hσ,_,_,hvalid,hseed,hfix,hdyn,htr⟩ := ht x hx
  apply hσ.fixed_errors
  obtain ⟨r,i,y,O,S,w,h,hrow,hw,hsh,hp,ho,hvel,hgen,hgap,hflow⟩ := hdyn
  let u : Fin (10*N) := ⟨0,by omega⟩
  let _ : Nonempty (↥S) := ⟨⟨i 0 u,h.table.principal 0 u⟩⟩
  have hplan := h.mesh.plan (G.fixed z hseed.initial hfix).1
  obtain ⟨h₁,h₂,h₃⟩ := ha b ⟨hb.1,hη'⟩ c ⟨hc'.1,hc₂⟩ hvalid hplan
  have hl := MeshGenerators.local_mix hg hc hvalid.motion hgen h₁ h₂ h₃
  have he' := hs hvalid h hseed hw hsh hp hrow hfix ho hvel hgen hgap hflow
  have h₀ := (hvalid.init.bounds ⟨hb.1.le,by linarith⟩ hc₂).2
  norm_num at h₀
  have hV := h₀.trans (show 11*b ≤ 1 by linarith)
  have hd : 0 ≤ trialError c b n N := by unfold trialError; positivity
  refine ⟨(fun t h => ⟨fun l => le_trans (by norm_num) ((hvel t h).1 l).1,(hvel t h).2⟩),
    (fun l => (ho.vel l).aestronglyMeasurable),(fun l => (ho.field l).aestronglyMeasurable),
    hl,he'.2.trans (mul_le_mul_of_nonneg_right ?_ hd),?_⟩
  · exact (mul_le_of_le_one_right hK.le hV).trans (le_max_left _ _)
  intro j ψ hψ
  exact (htr j ψ hψ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hd)

end Glass
