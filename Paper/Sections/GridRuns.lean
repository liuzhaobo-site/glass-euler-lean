import Paper.Sections.StrongGrid
import Paper.Sections.ReverseKinematics

/-! Lemma 6.1. Construction target after eliminating the spacing,
ordinary mass and residual assumptions. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H t w γ b c : ℝ} {L N n : ℕ} {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {κ ν : Type} [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}

def GridTrial (γ : ℝ) (H₀ φ : ℝ → ℝ)
    (J : Finset (Fin L)) (tag : CellTag (Fin L) N n) (W : Weights N c b)
    (F : MeshRun (Fin L) κ ν N n H) : Prop :=
  ∃ (σ : Equiv.Perm (Fin L)) (G : MeshRun (Fin L) κ ν N n H)
    (I : Finset (Fin L)) (τ : CellTag (Fin L) N n) (z : Slot I (n+1) (Fin (10*N))),
    Relabelled G F σ ∧ (∀ l, l ∈ I ↔ σ l ∈ J) ∧ (∀ j u, σ (τ j u) = tag j u) ∧
    G.Valid γ (reference γ) c b ∧ G.Seeded I z τ ∧ G.update I c b = z ∧
    GridMotion γ H₀ φ I τ W G

def GridRuns (γ H c b : ℝ) (H₀ φ : ℝ → ℝ) (n N : ℕ) : Prop :=
  ∃ (L : ℕ) (κ ν : Type) (_i₂ : Fintype κ) (_i₃ : Fintype ν)
    (J : Finset (Fin L)) (tag : CellTag (Fin L) N n)
    (F : MeshInput N n J H c b → MeshRun (Fin L) κ ν N n H),
    TrialRun.Regular F J ∧ (∀ x, (F x).Valid γ (reference γ) c b) ∧
    (∀ x, FirstPass γ J tag x.1 (F x)) ∧ (∀ x, (F x).Seeded J x.2.val tag) ∧
    ContinuousOn (fun z : MeshInput N n J H c b × ℝ × ℝ => (F z.1).U z.2.1 z.2.2)
      (univ ×ˢ Icc 0 H ×ˢ Icc 0 1) ∧ ∀ x, SlotFixed F x → GridTrial γ H₀ φ J tag x.1 (F x)


def GridConstruction : Prop :=
  ∀ γ : ℝ, 1 < γ → ∃ H c₀ : ℝ, ∃ H₀ φ : ℝ → ℝ,
    512 ≤ H ∧ 0 < c₀ ∧ IsCutProfile H₀ ∧ IsLeafKernel φ ∧
    ∀ c ∈ Ioc (0:ℝ) c₀, ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b ∈ Ioc (0:ℝ) b₀,
      ∀ n : ℕ, ∀ᶠ N : ℕ in atTop, GridRuns γ H c b H₀ φ n N

theorem kinematics_of_grid (ha : GridConstruction) : KinematicConstruction := by
  intro γ hg
  obtain ⟨H,c₀,H₀,φ,hH,hc₀,hc,hφ,hr⟩ := ha γ hg
  obtain ⟨ε,hε,hs⟩ := grid_kinematics (φ := φ) hg
    (show 0 ≤ H by linarith) hc
  refine ⟨H,min c₀ 1,H₀,φ,hH,lt_min hc₀ zero_lt_one,hc,hφ,?_⟩
  intro c h
  obtain ⟨h₀,h₁⟩ := le_min_iff.mp h.2
  obtain ⟨b₀,hb₀,hb⟩ := hr c ⟨h.1,h₀⟩
  refine ⟨min b₀ ε,lt_min hb₀ hε,?_⟩
  intro b h' n
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp h'.2
  filter_upwards [hb b ⟨h'.1,h₂⟩ n,hs b ⟨h'.1,h₃⟩ c ⟨h.1,h₁⟩ n] with N he ht
  obtain ⟨L,κ,ν,i₂,i₃,J,tag,F,hreg,hv,hm,hi,hu,hf⟩ := he
  refine ⟨L,κ,ν,i₂,i₃,J,tag,F,hreg,hv,hm,hi,hu,?_⟩
  intro x hx
  obtain ⟨σ,G,I,τ,z,hσ,hI,hτ,hvalid,hseed,hfix,hg'⟩ := hf x hx
  exact ⟨σ,G,I,τ,z,hσ,hI,hτ,hvalid,hseed,hfix,ht hvalid hseed hg'⟩

theorem reverse_target_of_grid (ha : GridConstruction) : ReverseTarget :=
  reverse_target_of_kinematics (kinematics_of_grid ha)

end Glass
