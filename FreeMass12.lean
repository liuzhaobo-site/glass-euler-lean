import FreeBook12

noncomputable section
open Set MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000
set_option Elab.async false

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x B : ℝ} {L N n : ℕ} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ}




namespace RateMap
open LeafTable Metric
open scoped NNReal


variable {a b δ : ℝ}


variable {X : Type} [TopologicalSpace X]
    {G : X → MeshRun (Fin L) κ ν N n H} {ι : Type} {i : SpeedBand}
    




open Rank
variable {ρ d C K D : ℝ} {A₀ : ℝ≥0} {J : Finset (Fin L)}
    {u : X → ℝ → SliceState L κ (Tags N)}
    (g : Inputs γ ρ d H u A₀)
    (H₀ : ℝ → ℝ) (hφ : IsLeafKernel φ) (hw : 0 < meshWidth 0 N)
    (M : Schedule H N S J) (hN : 0 < N) (flags : Fin L → κ → ℝ)
    (book : X → ℝ → ℝ → CrossingBook (Fin L) κ (Tags N))

namespace Inputs
theorem coefficients_run (n : ℕ) (v : X) (z : ℝ × ℝ) :
    let G := g.run H₀ hφ hw (meshCenter N) S M.d.time book n
    meshData γ (G v) H₀ (Equiv.refl _) M hN flags z =
      coefficients γ H H₀ φ S M.d.time (initialCenters u v)
        (u v z.1) z (M.routing hN H₀ (fun i t => (u v t).1.2 i) z) flags
        (localIndex hN z.2) := by
  intro G
  have hq : (fun i => bandsQ (G v).a (G v).d (G v).k z.1 i z.2) =
      (fun i => sliceQ φ (meshWidth 0 N) (meshCenter N) (u v z.1) i z.2) := by
    funext i
    rcases i with (l|i)|k <;> rfl
  have hr : runMixB γ (G v) z.1 z.2 =
      algebra γ H₀ φ S M.d.time (initialCenters u v) (u v z.1) z.1 z.2 := by
    rw [runMixB,hq]
    rfl
  simp only [meshData,akTarget,hr,coefficients]
  rfl

theorem rank_run (n : ℕ) (σ : Chart L) (v : X) (z : ℝ × ℝ) :
    let G := (g.reindex σ).run H₀ hφ hw (meshCenter N) S M.d.time book n
    meshData γ (G v) H₀ (Equiv.refl _) (ranked M σ) hN (flags ∘ σ) z =
      localData γ H₀ φ M hN flags u σ v z := by
  have h := (g.reindex σ).coefficients_run H₀ hφ hw (ranked M σ) hN (flags ∘ σ) book n v z
  dsimp only at h
  rw [Rank.routing] at h
  exact h

variable [FirstCountableTopology X] [CompactSpace X]
    (hr : Constants γ ρ d C K D V δ a b) (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hd : ∀ l i, flags l i = 0 ∨ flags l i = 1)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S))

include g hw hφ book hr hg hc hd hf in
theorem ranked_mass (n : ℕ) (e : Labels (Fin L) κ (Tags N)) (back : Bool) {initial : X → ℝ}
    (hi : Continuous initial) (σ : Chart L) :
    ∃ U : C(X,C(↥(Icc (0:ℝ) H),ℝ)), ∀ v t,
      U v t = clipped H back initial (charge γ H₀ φ M hN flags u e σ) v t := by
  have trial := (g.reindex σ).trial H₀ hφ hw (meshCenter N) S M.d.time book hr hg hc n
  obtain ⟨U,hU⟩ := trial.mass_map (D := flags ∘ σ) hg hc hr.calibrated
    (fun l i => hd (σ l) i) hf (Equiv.refl _) (ranked M σ) hN ((swapLabel κ (Tags N) σ).symm e)
    back hi
  have he (v : X) (z : ℝ × ℝ) := g.rank_run H₀ hφ hw M hN flags book n σ v z
  refine ⟨U,fun v t => ?_⟩
  have h := hU v t
  dsimp only at he
  simp only [he] at h
  exact h

omit [FirstCountableTopology X] [CompactSpace X] in
theorem glue_clipped {Z : X → Fin L → ℝ} (hz : Continuous Z)
    {f : Chart L → X → ℝ × ℝ → ℝ}
    (tie : ∀ {α β : Chart L} {v : X}, v ∈ sector Z α → v ∈ sector Z β → ∀ z,
      f β v z = f α v z)
    {back : Bool} {initial : X → ℝ}
    (h : ∀ σ, ∃ U : C(X,C(↥(Icc (0:ℝ) H),ℝ)), ∀ v t,
      U v t = clipped H back initial (f σ) v t) :
    ∃ U : C(X,C(↥(Icc (0:ℝ) H),ℝ)), ∀ v t,
      U v t = clipped H back initial (fun y => f (Tuple.sort (Z y)) y) v t := by
  choose W he using h
  have ht (v : X) (α β : Chart L) (ha : v ∈ sector Z α)
      (hb : v ∈ sector Z β) : W β v = W α v := by
    ext t
    rw [he,he]
    simp only [clipped,tie ha hb]
  have hW : Continuous (fun v => W (Tuple.sort (Z v)) v) :=
    continuous_iff_continuousAt.mpr fun v =>
      Rank.glue (g := fun σ v => W σ v) hz (fun σ => (W σ).continuous.continuousAt) (ht v)
  exact ⟨⟨_,hW⟩,fun v t => he (Tuple.sort (Z v)) v t⟩

include g hw hφ book hr hg hc hd hf in
theorem freeMass (n : ℕ) (e : Labels (Fin L) κ (Tags N)) (back : Bool) {initial : X → ℝ}
    (hi : Continuous initial) :
    ∃ U : C(X,C(↥(Icc (0:ℝ) H),ℝ)), ∀ v t,
      U v t = clipped H back initial
        (fun y => charge γ H₀ φ M hN flags u e (Tuple.sort (initialCenters u y)) y) v t := by
  exact glue_clipped (f := charge γ H₀ φ M hN flags u e) g.centers
    (fun ha hb => charge_tie γ H₀ φ M hN flags e ha hb)
    (g.ranked_mass H₀ hφ hw M hN flags book hr hg hc hd hf n e back hi)
end Inputs



end RateMap
end Glass.Reverse12.Weighted

