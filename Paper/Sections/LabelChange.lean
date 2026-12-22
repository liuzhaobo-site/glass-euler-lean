import Paper.Sections.MixRelabel
import Paper.Sections.FieldEvolution
import Paper.Sections.SmoothRuns

/-! The compact slot domain has no ordering constraint.
Only the fixed-point estimate is computed in a sorted chart. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]


variable {c b M : ℝ} {F G : MeshRun (Fin L) κ ν N n H}

def sortLabels (κ ν : Type) (σ : Equiv.Perm (Fin L)) :
    Equiv.Perm (Labels (Fin L) κ ν) :=
  Equiv.sumCongr (Equiv.sumCongr σ (Equiv.refl κ)) (Equiv.refl ν)

structure Relabelled (G F : MeshRun (Fin L) κ ν N n H) (σ : Equiv.Perm (Fin L)) : Prop where
  path : F.U = G.U
  center : ∀ l, F.a.X (σ l) = G.a.X l
  mass : ∀ l, F.a.m (σ l) = G.a.m l
  density : ∀ t i, bandsQ F.a F.d F.k t (sortLabels κ ν σ i) = bandsQ G.a G.d G.k t i
  speed : ∀ t i, F.v t (sortLabels κ ν σ i) = G.v t i
  field : ∀ t i, F.R t (sortLabels κ ν σ i) = G.R t i

namespace Relabelled
variable {σ : Equiv.Perm (Fin L)}

theorem signs (h : Relabelled G F σ)
    (hs : ∀ t ∈ Icc 0 H, (∀ l, 0 ≤ G.v t (la l)) ∧ ∀ i, G.v t (ld i) ≤ 0) :
    ∀ t ∈ Icc 0 H, (∀ l, 0 ≤ F.v t (la l)) ∧ ∀ i, F.v t (ld i) ≤ 0 := by
  intro t ht
  constructor
  · intro l
    obtain ⟨j,rfl⟩ := σ.surjective l
    exact (hs t ht).1 j |>.trans_eq (h.speed t (la j)).symm
  · intro i
    exact (h.speed t (ld i)).trans_le ((hs t ht).2 i)

theorem phi (h : Relabelled G F σ) : runPhi F = runPhi G := by
  funext t x
  unfold runPhi trialPhi mixPhi
  rw [← Equiv.sum_comp (sortLabels κ ν σ)]
  simp only [h.speed,h.density,h.field]

theorem transport (h : Relabelled G F σ) (γ : ℝ) :
    trialTransport γ F.U (bandsQ F.a F.d F.k) F.v F.R =
      trialTransport γ G.U (bandsQ G.a G.d G.k) G.v G.R := by
  funext z
  unfold trialTransport transportFlux
  rw [h.path,← Equiv.sum_comp (sortLabels κ ν σ)]
  simp only [h.speed,h.density,h.field]

theorem fixed_errors (h : Relabelled G F σ) (he : FixedErrors γ M G c b) :
    FixedErrors γ M F c b := by
  obtain ⟨hs,hv,hr,hm,hc,ht⟩ := he
  refine ⟨h.signs hs,?_,?_,hm.relabel (sortLabels κ ν σ) h.density h.field,?_,?_⟩
  · intro l
    obtain ⟨j,rfl⟩ := (sortLabels κ ν σ).surjective l
    simpa only [h.speed] using (show AEStronglyMeasurable
      (fun t => G.v t j) (dx H) from hv j)
  · intro l
    obtain ⟨j,rfl⟩ := (sortLabels κ ν σ).surjective l
    simp only [h.field]
    exact hr j
  · change (∫ z in strip 1 H, ‖compatError (trialZ γ F.U) (runPhi F) z.1 z.2‖) ≤ _
    rw [h.path,h.phi]
    exact hc
  · rw [h.transport γ]
    exact ht

end Relabelled
end Glass
