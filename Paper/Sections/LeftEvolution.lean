import Paper.Sections.BlendEvolution
import Paper.Sections.SpatialColumn
import Paper.Sections.CutBalance

/-! §9.3. The a-family evolution with the actual blended generator,
mass columns and fixed-mass derivative of the cut weights. -/
noncomputable section
open Filter Set
open scoped Matrix.Norms.Operator Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H t : ℝ} {H₀ : ℝ → ℝ} {L N n : ℕ} {κ ν : Type}
    [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H}

theorem left_evolution (hg : 1 < γ) (hc : IsCutProfile H₀) (ht : t ∈ Ioo 0 H)
    (hm : ∀ i, HasDerivAt (F.a.m i) (spaceRate F.P (la i) t) t)
    (hv : ∀ i, HasDerivAt (F.a.X i) (F.v t (la i)) t)
    (hφ : ∀ i, Differentiable ℝ (F.a.φ i))
    (hR : ∀ s ∈ Icc 0 H, ∀ i, F.R s (la i) = shockField γ (-1)
      (blendMass (groupWeight H₀ (meshWidth 0 N) (fun i => F.a.X i 0) s)
        (fun j => F.a.m j s) i))
    (S : Finset κ) (x : ℝ) :
    let A := fun s => mixR (F.a.labelDensity s x) (fun i => F.R s (la i))
    let B := fun y => mixPhi (F.a.labelDensity t y) (fun i => F.v t (la i)) (fun i => F.R t (la i))
    DifferentiableAt ℝ A t ∧ DifferentiableAt ℝ B x ∧
      deriv A t + deriv B x =
        (∑ l, spaceRate F.P (la l) t • baseDensity γ F H₀ S t (la l) x) +
        ∑ l, F.a.labelDensity t x l • cutSlope γ F.a H₀ (meshWidth 0 N) t l := by
  intro A B
  let p := groupWeight H₀ (meshWidth 0 N) (fun i => F.a.X i 0)
  let R := fun s i => shockField γ (-1) (blendMass (p s) (fun j => F.a.m j s) i)
  have hp (i j) : DifferentiableAt ℝ (fun s => p s i j) t :=
    (groupWeight_smooth hc _ _ i j).differentiable (by simp) _
  have hA : A =ᶠ[𝓝 t] (fun s => mixR (F.a.labelDensity s x) (R s)) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact congrArg (mixR (F.a.labelDensity s x)) (funext (hR s hs))
  have hB : B = fun y => mixPhi (F.a.labelDensity t y) (fun i => F.v t (la i)) (R t) := by
    funext y
    exact congrArg (mixPhi (F.a.labelDensity t y) (fun i => F.v t (la i)))
      (funext (hR t (Ioo_subset_Icc_self ht)))
  obtain ⟨hd,he,h⟩ := blend_evolution (x := x) (φ := F.a.φ) hg (-1) hm hv
    (fun i => hφ i _) hp
  rw [hB,hA.deriv_eq]
  exact ⟨hd.congr_of_eventuallyEq hA,he,h⟩

end Glass
