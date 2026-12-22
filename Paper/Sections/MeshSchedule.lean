import Paper.Sections.MeshRows
import Paper.Sections.PrincipalSeparation

/-! §§8–9. The same allocation data give all designations and the
actual rate discrepancy with the same columns. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H c b : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    {F : MeshRun (Fin L) κ ν N n H} {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν}
    {tag : CellTag (Fin L) N n} {i : Fin (n+1) → Fin (10*N) → κ} {S : Finset κ}
    {W : Weights N c b} {J : Finset (Fin L)} {O : Finset κ} {y : ν → ℝ}

structure MeshSchedule (J : Finset (Fin L)) (tag : CellTag (Fin L) N n)
    (W : Weights N c b) (F : MeshRun (Fin L) κ ν N n H)
    (r : Fin (10*N) ≃ ν) (i : Fin (n+1) → Fin (10*N) → κ)
    (y : ν → ℝ) (O S : Finset κ) (φ : ℝ → ℝ) : Prop where
  base : F.W 0 = W.val
  mesh : MeshAssignments F.a F.d F.k F.P y J O φ (meshWidth 0 N) F.τ F.y
  center : ∀ u, y (r u) = meshCenter N u
  site : ∀ j u, F.y (tag j u) = meshCenter N u
  mass : ∀ j u, F.d.m (i j u) 0 = b / 4^j.val
  hit : ∀ j u, F.d.X (i j u) (F.τ (tag j u)) = meshCenter N u
  table : PrincipalTable F i S
  cover : ∀ a ∈ S, ∃ j u, i j u = a
  unique : DyadicUnique i

theorem MeshRows.allPass (hr : MeshRows γ F H₀ r tag i S)
    (hc : IsCutProfile H₀) (hN : 0 < N)
    (hm : MeshSchedule J tag W F r i y O S φ) :
    AllPass γ J tag W F r i y O φ := by
  refine ⟨hm.base,?_,hm.mesh,hm.center,hm.site,hm.mass,hm.hit,?_⟩
  · intro d
    obtain ⟨u,rfl⟩ := r.surjective d
    rw [hm.center]
    exact meshCenter_mem hN _
  intro j u
  refine ⟨(hm.mesh.left _).2,(hm.mesh.right _).2,?_⟩
  filter_upwards [hr,hr.slice hc] with t ht hs
  filter_upwards [ht,hs] with x hx hs'
  intro h _
  obtain ⟨_,_,hd,Tad,Tak,Tkd,adOn,akOn,kdOn,he,_,hdest⟩ := hx
  refine ⟨(hdest u h).1,?_,_,fun l k => cellCorrection γ F.a F.U H₀ N (r.symm k) l t x,
    Tad,Tak,Tkd,adOn,akOn,kdOn,hs',he,(hdest u h).2 j,?_⟩
  · rw [hd,assignedFlag,ite_eq_left (show ∃ k v, tag k v = tag j u ∧ i k v = i j u from
      ⟨j,u,rfl,rfl⟩)]
  · simp [meshColumns,ld,hm.table.principal]

def rateError (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ)
    (S : Finset κ) (t x : ℝ) :=
  sumColumn (meshColumns γ F H₀ S t) (F.P t x).rate - (runMixSum γ F t x -
    ∑ u, ∑ l, cellCorrection γ F.a F.U H₀ N u l t x)

theorem MeshRows.rate_error (hr : MeshRows γ F H₀ r tag i S) (hN : 0 < N) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1),
      ‖rateError γ F H₀ S t x‖ ≤
        ∑ u, projectionTotal (paidRadius γ F r u) (cellCorrection γ F.a F.U H₀ N u) t x := by
  filter_upwards [hr,ae_restrict_mem measurableSet_Icc] with t ht hmem
  filter_upwards [ae_restrict_of_ae ht,ae_restrict_mem measurableSet_Ioo] with x hx hmx
  obtain ⟨_,_,_,_,_,_,_,_,_,he,hw,_⟩ := hx
  exact he.rate_residual hmem (hw (physical_mesh_cover hN hmx))

end Glass
