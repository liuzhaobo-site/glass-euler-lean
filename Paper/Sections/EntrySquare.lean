import Paper.Sections.EntryLeaf
import Paper.Sections.EntryMassControl
import Paper.Sections.MeshLoss

/-! §9.1. Absolute mesh costs from the ℓ² norm at first entry.
The constants are chosen before the labels, meshes and generations. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}


variable {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν] {H₀ φ : ℝ → ℝ}

def entrySquare {σ : Type} [Fintype σ] [Nonempty σ] (D : σ → ℝ → ℝ)
    (a : TrialBand (Fin L) .a H) (H₀ : ℝ → ℝ) (w : ℝ) (j : ℕ) :=
  let inside := waveInside D H j a.X
  let p := groupWeight H₀ w (fun i => a.X i 0)
  let g := entryClass H p inside
  ∑ u, (entryMass g (entryLeaf a H₀ w inside) u)^2

structure PrincipalTable (F : MeshRun (Fin L) κ ν N n H)
    (i : Fin (n+1) → Fin (10*N) → κ) (S : Finset κ) : Prop where
  principal : ∀ j u, i j u ∈ S
  start : ∀ j u, F.d.X (i j u) 0 = dyadic H j.val (meshCenter N u)
  fine : ∀ j : Fin (n+1), meshWidth 0 N ≤ (1/(2:ℝ)^j.val)/8

theorem entry_square_cost (hg : 1 < γ) (hH : 512 ≤ H) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {F : MeshRun (Fin L) κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
      {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
      {y : ν → ℝ} {O : Finset κ} {w : ℕ → Fin (10*N) → ℝ}
      {S : Finset κ} [Nonempty (↥S)],
      0 < N → F.Valid γ (reference γ) c b → AllPass γ J tag W F r i y O φ →
      F.Seeded J z tag → RealCosts F H₀ φ i w → SharedSpeed F.a H₀ (meshWidth 0 N) →
      PrincipalTable F i S → ∀ j : Fin (n+1),
      (∑ u, w (j.val+1) u) ≤ C * entrySquare (fun k : S => F.d.X k) F.a H₀ (meshWidth 0 N) j.val := by
  obtain ⟨ε,hε,hm⟩ := entry_mass_control hg (show 0 ≤ H by linarith)
  obtain ⟨C,hC,he⟩ := bandCost_mesh hc hφ
  refine ⟨ε,C*4,hε,by positivity,?_⟩
  intro b hb c hc' κ ν _ _ L N n J tag F W z r i y O w S _ hN hv ha hi hw hs hp j
  let D := fun k : S => F.d.X k.val
  let p := groupWeight H₀ (meshWidth 0 N) (fun i => F.a.X i 0)
  let inside := waveInside D H j.val F.a.X
  let g := entryClass H p inside
  let B := entryLeaf F.a H₀ (meshWidth 0 N) inside
  have hω := mesh_width_pos 0 hN
  have hsys : EntrySystem H p inside :=
    wave_entry_system (K := fun k : S => F.d.A k) (by linarith) hc hω
      (fun k => F.d.lip k) (fun k => (ha.mesh.right k).1) F.a.lip hv.vel
  have hit (u) : ∃ τ ∈ Icc 0 H, |τ-H/2| ≤ 200 ∧ F.d.X (i j u) τ = meshCenter N u := by
    have ht := ha.mesh.target (tag j u) ((hi.covers _).mpr ⟨j,u,rfl⟩)
    exact ⟨_,ht.1,ht.2.2,ha.hit j u⟩
  have hb' (l) := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (entryLeaf_nonneg hsys l)
  have hcost := he hH hN j.val F.a F.d (i j) g (fun l => 2*B l) hb' hit
  have hcost' := hcost (fun u t ht l m hpair =>
    entryLeaf_pair (D := D) (i := ⟨i j u,hp.principal j u⟩) hsys (hm b hb c hc' hv)
      hc hφ hω (hp.fine j) hs (hp.start j u) ht hpair)
  have hdouble (u) : entryMass g (fun l => 2*B l) u = 2 * entryMass g B u := by
    unfold entryMass
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by split <;> simp
  have eq : (∑ u, (entryMass g (fun l => 2*B l) u)^2) = 4 * ∑ u, (entryMass g B u)^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [hdouble]; ring
  rw [eq,← mul_assoc] at hcost'
  exact (Finset.sum_congr rfl (fun u _ => hw.2 u j)).trans_le hcost'

end Glass
