import Paper.Sections.ReverseCells
import Paper.Sections.TransportEstimate

/-! §9.3. The two remaining errors use the same trial fields as (7.6). -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {N n : ℕ}

def RunErrors (γ M : ℝ) (F : MeshRun ι κ ν N n H) (c b : ℝ) : Prop :=
  let q := bandsQ F.a F.d F.k
  let Z := trialZ γ F.U
  let Φ := trialPhi q F.v F.R
  let η := trialError c b n N
  (∀ t ∈ Icc 0 H, (∀ l, 0 ≤ F.v t (la l)) ∧ ∀ i, F.v t (ld i) ≤ 0) ∧
  StripMeasurable 1 H F.U ∧
  (∀ᵐ x ∂dx 1, AbsolutelyContinuousOnInterval (fun t => Z t x) 0 H) ∧
  IntegrableOn (fun z => ‖Φ z.1 z.2‖) (strip 1 H) ∧
  IntegrableOn (fun z => ‖compatError Z Φ z.1 z.2‖) (strip 1 H) ∧
  TrialPairings γ H F.U q F.v F.R ∧
  (∫ z in strip 1 H, ‖compatError Z Φ z.1 z.2‖) ≤ M * η ∧
  ∀ i : Fin 3, ∀ φ : Test, UnitTest 1 H φ →
    |∫ z in strip 1 H, trialTransport γ F.U q F.v F.R z i * φ z| ≤ M * η

def PrecisionRuns (γ H c b L : ℝ) (n N : ℕ) : Prop :=
  ∃ (ι κ ν : Type) (_i₁ : Fintype ι) (_i₂ : Fintype κ) (_i₃ : Fintype ν)
    (J : Finset ι) (tag : CellTag ι N n) (F : MeshInput N n J H c b → MeshRun ι κ ν N n H),
    TrialRun.Regular F J ∧ (∀ x, (F x).Valid γ (reference γ) c b) ∧
    (∀ x, FirstPass γ J tag x.1 (F x)) ∧ (∀ x, (F x).Seeded J x.2.val tag) ∧
    TrialContinuous H (fun x => (F x).U) ∧ ∀ x, SlotFixed F x → RunErrors γ L (F x) c b

end Glass
