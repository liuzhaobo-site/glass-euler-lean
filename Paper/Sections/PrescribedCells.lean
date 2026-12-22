import Paper.Sections.RunEndpoint
import Paper.Sections.InitialOutput
import Paper.Sections.MeshStationary

/-! §9.2. A designated generation-zero crossing in each cell suffices
for the lower bound on the actual terminal stationary density. -/
open Real Set
namespace Glass

variable {ι κ ν α : Type} [Fintype ι] [Fintype κ] [Fintype ν] {n N : ℕ}
    {γ h A K c b H : ℝ} {φ : ℝ → ℝ} {W : Weights N c b} {F : TrialRun ι κ ν α n H}

theorem prescribed_cells (hg : 1 < γ) (hh : 0 < h) (hA : 0 < A)
    (hc : 0 < c) (hb : 0 < b) (hs : c ≤ (amountCoeff γ h A K)^2)
    (hN : 0 < N) (hφ : IsLeafKernel φ)
    (hcell : ∀ i : Fin (10*N), ∃ (r : ν) (l : ι) (j : κ) (τ : ℝ),
      F.k.X r H = meshCenter N i ∧ F.k.φ r = leafShape φ (2*meshWidth 0 N) ∧
      CellCrossing γ h A (exp (-K)) (scaledTarget W.val (generationMass c b 0) i)
        b H (meshWidth 0 N ^ 5) (meshWidth 0 N ^ 5) (meshWidth 0 N) (meshCenter N i)
        τ φ (F.a.X l) (F.d.X j) (F.a.m l) (F.d.m j) (stationaryBirth F.P r) ∧
      StationaryBalance K H (F.k.m r) (stationaryExponent F.k F.P r) (stationaryBirth F.P r)) :
    Prescribed F W := by
  intro i x hx _
  obtain ⟨r,l,j,τ,hy,hshape,hcross,hbalance⟩ := hcell i
  have ht : H ∈ Icc 0 H := right_mem_Icc.mpr (hcross.time.1.trans hcross.time.2)
  have hout := initial_output hg hh hA hc hb hs (fun u => (W.property.1 u).1)
    W.property.2 i hφ (mesh_width_pos 0 hN) (meshCenter_dist hN i hx) hcross hbalance
  have hl : W.val i / meshWidth 0 N ≤ F.k.labelDensity H x r := by
    rw [TrialBand.labelDensity,hshape,hy]
    exact hout
  exact hl.trans (Finset.single_le_sum (f := F.k.labelDensity H x)
    (fun r' _ => F.k.density_pos ht x r') (Finset.mem_univ r))

end Glass
