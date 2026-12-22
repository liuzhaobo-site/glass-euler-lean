import Paper.Sections.CellCorrection
import Paper.Sections.CorrectionMeasure
import Paper.Sections.RadiusMeasure

/-! §9.2. Measurable representatives suffice for the two inputs of
the projection. All estimates will be restricted to the physical times. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}


local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {ι κ ν α : Type} {L N n : ℕ}

structure TrialRun.Observables (γ : ℝ) (F : TrialRun ι κ ν α n H) : Prop where
  matrix : Measurable (Function.uncurry (trialZ γ F.U))
  xa : ∀ l, Measurable (F.a.X l)
  ma : ∀ l, Measurable (F.a.m l)
  xd : ∀ l, Measurable (F.d.X l)
  md : ∀ l, Measurable (F.d.m l)
  xk : ∀ l, Measurable (F.k.X l)
  massK : ∀ l, Measurable (F.k.m l)
  vel : ∀ l, Measurable (fun t => F.v t l)
  field : ∀ l, Measurable (fun t => F.R t l)

theorem TrialRun.Observables.projection [Fintype κ] [Fintype ν]
    {F : MeshRun (Fin L) κ ν N n H} {H₀ : ℝ → ℝ} (ho : F.Observables γ)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (r : Fin (10*N) → ν) :
    (∀ u l, Measurable (fun z : ℝ × ℝ => paidRadius γ F r u l z.1 z.2)) ∧
    ∀ u l, Measurable (fun z : ℝ × ℝ =>
      ‖cellCorrection γ F.a F.U H₀ N u l z.1 z.2‖) := by
  have hq := bandsQ_measurable F.a F.d F.k ho.xa ho.ma ho.xd ho.md ho.xk ho.massK
  refine ⟨paidRadius_measurable γ F r ho.matrix hq ho.vel ho.field,?_⟩
  intro u l
  have hd := group_correction_measurable F.a F.U γ H₀ (meshWidth 0 N) l hg hc ho.matrix ho.ma ho.xa
  have hm := (F.a.labelDensity_measurable l (ho.xa l) (ho.ma l)).smul (hd.comp measurable_fst)
  have he := hm.indicator (measurable_snd (show MeasurableSet (meshCell 0 N u.val) from measurableSet_Icc))
  convert he.norm using 1
  funext z
  by_cases h : z.2 ∈ meshCell 0 N u.val <;> simp [cellCorrection,indicator,h]

end Glass
