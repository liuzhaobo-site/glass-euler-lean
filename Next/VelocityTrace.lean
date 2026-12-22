import Next.RowRange
import Next.SliceFluxContinuous
import Next.SlicePhiLip

/-! §8.4. Joint continuity on the admissible state domain with a fixed
launch step and cut pattern, and restriction to continuous trajectories. -/
noncomputable section
open Set Metric
open scoped Matrix.Norms.Operator NNReal
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ w r δ C K D : ℝ} {φ H₀ : ℝ → ℝ}
    {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]

theorem SpeedRange.velocity_continuousOn (h : SpeedRange γ r δ C K D)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ) (a : ℝ) (P : CutPattern L)
    (i : Labels (Fin L) κ ν) :
    ContinuousOn (fun z : SliceState L κ ν × (Fin L → ℝ) × ℝ =>
      sliceVelocity γ H₀ φ w z.2.1 Y S τ a P z.2.2 z.1 i)
      ({v : SliceState L κ ν | positiveTotal v.2.1 ≤ δ ∧
        v.2.2 ∈ closedBall (stateMatrix γ (reference γ)) r} ×ˢ univ) := by
  obtain ⟨A,hA,ha⟩ := h.velocity_lip L κ ν hg hc hφ hw
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith _ ⟨A,hA.le⟩ ?_ ?_
  · intro v hv
    exact (h.velocity_continuous hg hc hφ hw Y S τ a P v hv.1 hv.2 i).continuousOn
  · intro q _
    apply LipschitzOnWith.of_dist_le_mul
    intro v hv v' hv'
    rw [Real.dist_eq]
    exact ha q.1 Y S τ a P q.2 v v' hv.1 hv'.1 hv.2 hv'.2 i

private theorem continuous_trace {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : Y → ℝ → X → ℝ) {s : Set X}
    (hf : ContinuousOn (fun z : X × Y × ℝ => f z.2.1 z.2.2 z.1) (s ×ˢ univ))
    (y : Y) {v : ℝ → X} (hv : Continuous v) (hs : ∀ t, v t ∈ s) :
    Continuous (fun t => f y t (v t)) :=
  hf.comp_continuous (hv.prodMk (continuous_const.prodMk continuous_id))
    (fun t => ⟨hs t,mem_univ _⟩)

theorem SpeedRange.velocity_trace (h : SpeedRange γ r δ C K D)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ) (a : ℝ) (P : CutPattern L)
    (v : ℝ → SliceState L κ ν) (hv : Continuous v)
    (hb : ∀ t, positiveTotal (v t).2.1 ≤ δ)
    (hm : ∀ t, (v t).2.2 ∈ closedBall (stateMatrix γ (reference γ)) r)
    (i : Labels (Fin L) κ ν) :
    Continuous (fun t => sliceVelocity γ H₀ φ w Z Y S τ a P t (v t) i) :=
  continuous_trace (fun z t u => sliceVelocity γ H₀ φ w z Y S τ a P t u i)
    (h.velocity_continuousOn hg hc hφ hw Y S τ a P i) Z hv (fun t => ⟨hb t,hm t⟩)

end Glass.LeafTable
