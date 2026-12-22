import Paper.Sections.TransportBudget
import Paper.Sections.ReverseDynamics

/-! §9.3. The fixed point uses prescribed velocities and launch geometry.
No bound on its compatibility or transport residual is assumed. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H t w γ b c : ℝ} {L N n : ℕ} {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {κ ν : Type} [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}

def Kinematics (γ : ℝ) (H₀ φ : ℝ → ℝ) (J : Finset (Fin L)) (tag : CellTag (Fin L) N n)
    (W : Weights N c b) (F : MeshRun (Fin L) κ ν N n H) : Prop :=
  ∃ (r : Fin (10*N) ≃ ν) (i : Fin (n+1) → Fin (10*N) → κ) (y : ν → ℝ)
    (O S : Finset κ) (w : ℕ → Fin (10*N) → ℝ),
    MeshSchedule J tag W F r i y O S φ ∧ MeshRows γ F H₀ r tag i S ∧
    RealCosts F H₀ φ i w ∧ SharedSpeed F.a H₀ (meshWidth 0 N) ∧ PrincipalMotion γ F S ∧
    F.Observables γ ∧ (∀ t ∈ Icc 0 H,
      (∀ l, F.v t (la l) ∈ Icc (1/2:ℝ) 3) ∧ ∀ i, F.v t (ld i) ≤ 0) ∧
    MeshGenerators γ F H₀ S ∧ MeshGaps F H₀ S ∧ (∀ᵐ t ∂dx H, CenterFlow F t) ∧
    WaveMotion γ F H₀ ∧ LaunchSteps F S ∧ OrdinarySpeed γ F S

def KinematicTrial (γ : ℝ) (H₀ φ : ℝ → ℝ)
    (J : Finset (Fin L)) (tag : CellTag (Fin L) N n) (W : Weights N c b)
    (F : MeshRun (Fin L) κ ν N n H) : Prop :=
  ∃ (σ : Equiv.Perm (Fin L)) (G : MeshRun (Fin L) κ ν N n H)
    (I : Finset (Fin L)) (τ : CellTag (Fin L) N n) (z : Slot I (n+1) (Fin (10*N))),
    Relabelled G F σ ∧ (∀ l, l ∈ I ↔ σ l ∈ J) ∧ (∀ j u, σ (τ j u) = tag j u) ∧
    G.Valid γ (reference γ) c b ∧ G.Seeded I z τ ∧ G.update I c b = z ∧
    Kinematics γ H₀ φ I τ W G

def KinematicRuns (γ H c b : ℝ) (H₀ φ : ℝ → ℝ) (n N : ℕ) : Prop :=
  ∃ (L : ℕ) (κ ν : Type) (_i₂ : Fintype κ) (_i₃ : Fintype ν)
    (J : Finset (Fin L)) (tag : CellTag (Fin L) N n)
    (F : MeshInput N n J H c b → MeshRun (Fin L) κ ν N n H),
    TrialRun.Regular F J ∧ (∀ x, (F x).Valid γ (reference γ) c b) ∧
    (∀ x, FirstPass γ J tag x.1 (F x)) ∧ (∀ x, (F x).Seeded J x.2.val tag) ∧
    ContinuousOn (fun z : MeshInput N n J H c b × ℝ × ℝ => (F z.1).U z.2.1 z.2.2)
      (univ ×ˢ Icc 0 H ×ˢ Icc 0 1) ∧ ∀ x, SlotFixed F x → KinematicTrial γ H₀ φ J tag x.1 (F x)

theorem dynamics_of_kinematic_runs (hg : 1 < γ) (hH : 0 ≤ H) (hc : IsCutProfile H₀) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
      ∀ n N : ℕ, KinematicRuns γ H c b H₀ φ n N → DynamicRuns γ H c b K H₀ φ n N := by
  obtain ⟨α,K,hα,hK,hr⟩ := transport_budget hg hH hc
  refine ⟨min α (1/11),K,by positivity,hK,?_⟩
  intro b hb c hc' n N
  obtain ⟨ha,hb'⟩ := le_min_iff.mp hb.2
  rintro ⟨L,κ,ν,i₂,i₃,J,tag,F,hreg,hv,hm,hi,hu,ht⟩
  refine ⟨L,κ,ν,i₂,i₃,J,tag,F,hreg,hv,hm,hi,hu,?_⟩
  intro x hx
  obtain ⟨σ,G,I,τ,z,hσ,hI,hτ,hvalid,hseed,hfix,hkin⟩ := ht x hx
  obtain ⟨r,i,y,O,S,w,h,hrow,hw,hsh,hp,ho,hvel,hgen,hgap,hflow,hwm,hl,he⟩ := hkin
  refine ⟨σ,G,I,τ,z,hσ,hI,hτ,hvalid,hseed,hfix,
    ⟨r,i,y,O,S,w,h,hrow,hw,hsh,hp,ho,hvel,hgen,hgap,hflow⟩,?_⟩
  intro j ψ hψ
  have h₀ := (hvalid.init.bounds ⟨hb.1.le,by linarith only [hb']⟩ hc'.2).2
  norm_num at h₀
  have hV := h₀.trans (show 11*b ≤ 1 by linarith)
  have hsign := fun t ht =>
    And.intro (fun l => le_trans (by norm_num : (0:ℝ) ≤ 1/2) ((hvel t ht).1 l).1) (hvel t ht).2
  have htr := hr b ⟨hb.1,ha⟩ c hc' hvalid h hseed hfix ho hsign hsh hgap hgen hp hflow hwm
    hl he j ψ hψ
  refine htr.trans ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK.le hV)
    (sqrt_nonneg _)).trans ?_)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hK.le

end Glass
