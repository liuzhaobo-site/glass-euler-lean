import Paper.Sections.MoveOne
import Paper.Sections.SourceSplit
import Paper.Sections.RateIntegral
import Paper.Sections.ColumnSupport

/-! §9.3. Moving the allocation of every label, including receivers of zero mass. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]


theorem moved_slice {t C : ℝ} {F : MeshRun (Fin L) κ ν N n H} {H₀ : ℝ → ℝ}
    {S : Finset κ} (hg : 1 < γ) (hw : 0 ≤ meshWidth 0 N)
    (hp : ∀ e, Integrable (fun x => (F.P t x).rate e))
    (hi : ∀ e, Integrable (spatialColumn γ F H₀ S t e) ∧
      (∫ x, ‖spatialColumn γ F H₀ S t e x‖) ≤ C)
    (hs : ∀ᵐ x, ∀ e, (F.P t x).rate e ≠ 0 →
      |x-bandsCenter F.a F.d F.k t e| ≤ 4*√(meshWidth 0 N))
    (hj : ∀ e x, spatialColumn γ F H₀ S t e x ≠ 0 →
      |x-bandsCenter F.a F.d F.k t e| ≤ 4*√(meshWidth 0 N)) :
    Integrable (moved γ F H₀ S t) ∧
    PrimitiveBound (moved γ F H₀ S t) (16*√(meshWidth 0 N)*C * rateTotal F.P t) := by
  let f := fun e x => spaceRate F.P e t • spatialColumn γ F H₀ S t e x -
    (F.P t x).rate e • meshColumns γ F H₀ S t e
  have hf (e) : Integrable (f e) := by
    unfold f
    rw [← spatial_integral hg]
    exact move_one_integrable (hp e) (hi e).1
  refine ⟨integrable_finsetSum _ (fun i _ => hf i),?_⟩
  rw [rateTotal,Finset.mul_sum]
  refine PrimitiveBound.sum (f := f) ?_ (fun i => (hf i).integrableOn)
  intro e
  unfold f
  rw [← spatial_integral hg]
  exact move_one (a := bandsCenter F.a F.d F.k t e) hw (hp e) (hi e).1 (hi e).2
    (hs.mono fun _ h => h e) (ae_of_all _ (hj e))

end Glass
