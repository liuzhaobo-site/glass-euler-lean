import Paper.Sections.RunProjection
import Paper.Sections.Observables
import Paper.Sections.BandCost

/-! The projection loss for (7.6) summed over all cells, using the
actual cut averages, cell costs, and acoustic-stationary brackets. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}


variable {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]

def RealCosts (F : MeshRun (Fin L) κ ν N n H) (H₀ φ : ℝ → ℝ)
    (i : Fin (n+1) → Fin (10*N) → κ) (w : ℕ → Fin (10*N) → ℝ) : Prop :=
  (∀ j : Fin (n+1), w j.val = F.W j) ∧
  ∀ u, ∀ j : Fin (n+1), w (j.val+1) u = cellCost j.val H (meshCenter N u)
    (meshWidth 0 N) (fun _ : Unit => F.d.X (i j u))
    (fun _ => bandCost F.a H₀ φ (meshWidth 0 N) (meshCenter N u)) ()

def meshLoss (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ)
    (r : Fin (10*N) → ν) :=
  ∑ u : Fin (10*N), ∫ t in Ioo 0 H, ∫ x in meshCell 0 N u.val,
    projectionTotal (paidRadius γ F r u) (cellCorrection γ F.a F.U H₀ N u) t x

theorem mesh_loss {H₀ : ℝ → ℝ} (hg : 1 < γ) (hH : 512 ≤ H) (hp : IsCutProfile H₀)
    (G : ℝ) (hG : 0 < G) :
    ∃ ε c₁ D : ℝ, 0 < ε ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧ 0 < D ∧
    ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) c₁,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {F : MeshRun (Fin L) κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
      {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
      {y : ν → ℝ} {O : Finset κ} {φ : ℝ → ℝ} {w : ℕ → Fin (10*N) → ℝ},
      0 < N → F.Valid γ (reference γ) c b → AllPass γ J tag W F r i y O φ →
      F.Seeded J z tag → F.update J c b = z → ShareBound G c b F w →
      RealCosts F H₀ φ i w → F.Observables γ → SharedSpeed F.a H₀ (meshWidth 0 N) →
      (∀ t ∈ Icc 0 H, (∀ l, F.v t (la l) ∈ Icc (1/2:ℝ) 3) ∧ ∀ i, F.v t (ld i) ≤ 0) →
      meshLoss γ F H₀ r ≤ D*(11*b)*(generationMass c b n)^2 := by
  obtain ⟨η,C,hη,hC,hcut⟩ := cell_correction_bound hg (show 0 ≤ H by linarith) hp
  obtain ⟨ε,c₁,hε,hc₁,hle,hproj⟩ := run_projection hg hH G C hC
  refine ⟨min ε η,c₁,C*4*G,by positivity,hc₁,hle,by positivity,?_⟩
  intro b hb c hc κ ν _ _ L N n J tag F W z r i y O φ w hN hv ha hi hz hs hw ho hg' hvel
  obtain ⟨he,ht⟩ := le_min_iff.mp hb.2
  obtain ⟨hm,hd⟩ := ho.projection hg hp r
  have hker := ha.mesh.kernel
  have hv' (t) (ht : t ∈ Icc 0 H) := (hvel t ht).1
  have hbound := hcut b ⟨hb.1,ht⟩ c ⟨hc.1,hc.2.trans hle⟩ hv
    (fun t ht => ⟨fun l => (by norm_num : (0:ℝ) ≤ 1/2).trans (hv' t ht l).1,(hvel t ht).2⟩)
    hker ha.mesh.small (fun l => (ha.mesh.left l).2) hg'
  exact hproj b ⟨hb.1,he⟩ c hc hN hv ha hi hz hs hv' hm hd
    (fun u => bandCost_continuous F.a hp hker _ (meshCenter N u)) hw.2 hbound

end Glass
