import Next.ClippedState
import Next.VelocityTrace

/-! §§7–8. Read an allocation at an arbitrary time using the velocity
given by the field itself, including the times where the partition changes. -/
noncomputable section
open Set MeasureTheory Metric
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H γ c b r δ C K D : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {v : ℝ → EState H N n}

def traceSpeed (γ : ℝ) (H₀ φ : ℝ → ℝ) (Z : Fin (count H N n) → ℝ)
    (j : LaunchBatch H N) (v : ℝ → EState H N n) (t : ℝ) :=
  sliceVelocity γ H₀ φ (meshWidth 0 N) Z (meshCenter N) (principalSet H N n)
    (TrialLabels.table H N n).time (launchTime j) (pattern H₀ (meshWidth 0 N) Z t) t (v t)

theorem traceSpeed_measurable (hr : SpeedRange γ r δ C K D) (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < meshWidth 0 N)
    (Z : Fin (count H N n) → ℝ) (j : LaunchBatch H N)
    (hv : Continuous v) (hb : ∀ t, positiveTotal (v t).2.1 ≤ δ)
    (hm : ∀ t, (v t).2.2 ∈ closedBall (stateMatrix γ (reference γ)) r)
    (i : FieldLabel H N n) : Measurable (fun t => traceSpeed γ H₀ φ Z j v t i) := by
  let P := pattern H₀ (meshWidth 0 N) Z
  let f := fun Q t => sliceVelocity γ H₀ φ (meshWidth 0 N) Z (meshCenter N)
    (principalSet H N n) (TrialLabels.table H N n).time (launchTime j) Q t (v t) i
  have hf (Q) : Measurable (f Q) :=
    (hr.velocity_trace hg hc hφ hw Z (meshCenter N) (principalSet H N n)
      (TrialLabels.table H N n).time (launchTime j) Q v hv hb hm i).measurable
  change Measurable (fun t => f (P t) t)
  intro s hs
  have he : (fun t => f (P t) t) ⁻¹' s = ⋃ Q, {t | P t = Q} ∩ (f Q ⁻¹' s) := by
    ext t
    simp
  rw [he]
  exact .iUnion fun Q => (measurableSet_pattern hc _ Z Q).inter (hf Q hs)

def withTraceSpeed (F : FieldRun H N n) (γ : ℝ) (H₀ φ : ℝ → ℝ)
    (Z : Fin (count H N n) → ℝ) (j : LaunchBatch H N) (v : ℝ → EState H N n) :
    FieldRun H N n := { F with v := traceSpeed γ H₀ φ Z j v }

theorem withTraceSpeed_observables {F : FieldRun H N n} (ho : F.Observables γ)
    (hr : SpeedRange γ r δ C K D) (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < meshWidth 0 N)
    (Z : Fin (count H N n) → ℝ) (j : LaunchBatch H N)
    (hv : Continuous v) (hb : ∀ t, positiveTotal (v t).2.1 ≤ δ)
    (hm : ∀ t, (v t).2.2 ∈ closedBall (stateMatrix γ (reference γ)) r) :
    (withTraceSpeed F γ H₀ φ Z j v).Observables γ :=
  ⟨ho.matrix,ho.xa,ho.ma,ho.xd,ho.md,ho.xk,ho.massK,
    traceSpeed_measurable hr hg hc hφ hw Z j hv hb hm,ho.field⟩

end Glass.LeafTable
