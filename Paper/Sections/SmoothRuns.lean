import Paper.Sections.RunErrors
import Paper.Sections.CompatIntegrable
import Paper.Sections.RunMatrixAC
import Paper.Sections.LocalMix
import Paper.Sections.ContinuousTrials

/-! §9.3. The two remaining errors use the same trial fields as (7.6). -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {N n : ℕ}

def FixedErrors (γ M : ℝ) (F : MeshRun ι κ ν N n H) (c b : ℝ) : Prop :=
  let q := bandsQ F.a F.d F.k
  let Z := trialZ γ F.U
  let Φ := trialPhi q F.v F.R
  let η := trialError c b n N
  (∀ t ∈ Icc 0 H, (∀ l, 0 ≤ F.v t (la l)) ∧ ∀ i, F.v t (ld i) ≤ 0) ∧
  (∀ l, AEStronglyMeasurable (fun t => F.v t l) (dx H)) ∧
  (∀ l, AEStronglyMeasurable (fun t => F.R t l) (dx H)) ∧
  LocalMix H q F.R ∧
  (∫ z in strip 1 H, ‖compatError Z Φ z.1 z.2‖) ≤ M * η ∧
  ∀ i : Fin 3, ∀ φ : Test, UnitTest 1 H φ →
    |∫ z in strip 1 H, trialTransport γ F.U q F.v F.R z i * φ z| ≤ M * η

def SmoothRuns (γ H c b L : ℝ) (n N : ℕ) : Prop :=
  ∃ (ι κ ν : Type) (_i₁ : Fintype ι) (_i₂ : Fintype κ) (_i₃ : Fintype ν)
    (J : Finset ι) (tag : CellTag ι N n) (F : MeshInput N n J H c b → MeshRun ι κ ν N n H),
    TrialRun.Regular F J ∧ (∀ x, (F x).Valid γ (reference γ) c b) ∧
    (∀ x, FirstPass γ J tag x.1 (F x)) ∧ (∀ x, (F x).Seeded J x.2.val tag) ∧
    ContinuousOn (fun z : MeshInput N n J H c b × ℝ × ℝ => (F z.1).U z.2.1 z.2.2)
      (univ ×ˢ Icc 0 H ×ˢ Icc 0 1) ∧ ∀ x, SlotFixed F x → FixedErrors γ L (F x) c b

theorem precision_of_smooth (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
      ∀ L n N, SmoothRuns γ H c b L n N → PrecisionRuns γ H c b L n N := by
  obtain ⟨ε,hε,ha⟩ := run_matrix_ac hg hH
  refine ⟨ε,hε,?_⟩
  rintro b hb c hc L n N ⟨ι,κ,ν,i₁,i₂,i₃,J,tag,F,hr,hv,hp,hs,hu,hf⟩
  refine ⟨ι,κ,ν,i₁,i₂,i₃,J,tag,F,hr,hv,hp,hs,
    trial_continuous_of_joint (U := fun x => (F x).U) hu,?_⟩
  intro x hx
  obtain ⟨hsg,hvel,hR,hm,he⟩ := hf x hx
  have hvar := hm.variation
    (fun t ht i => (bandsQ_spec (F x).a (F x).d (F x).k ht i).2.2)
    (fun t ht i => (bandsQ_spec (F x).a (F x).d (F x).k ht i).2.1)
  obtain ⟨⟨J',hl⟩,hac⟩ := ha b hb c hc (hv x) hsg hvar
  have hux : ContinuousOn (Function.uncurry (F x).U) (Icc 0 H ×ˢ Icc (0:ℝ) 1) :=
    hu.comp (f := fun z => (x,z)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz => ⟨mem_univ _,hz⟩)
  have hmi := (hv x).motion.compat_integrable hg hH hvel hR hux hl
  obtain ⟨hsm,hpair,hφ⟩ := (hv x).motion.run_integrable hg hH hvel hR hux hmi
  exact ⟨hsg,hsm,Eventually.of_forall hac,hφ,hmi,hpair,he⟩

end Glass
