import FreeOrder12

noncomputable section
open Set MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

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
    



variable {ρ d C K D : ℝ} {u : X → ℝ → SliceState L κ ν}
    {Y : ν → ℝ} {Z₀ : X → Fin L → ℝ}



open Rank

def freeMean (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ)
    (Z₀ : X → Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ)
    (u : X → ℝ → SliceState L κ ν) (v : X) :=
  let σ := Tuple.sort (Z₀ v)
  meanRHS γ H₀ φ w (starts Z₀ σ) Y S τ (branch u σ) v

def freeSpeed (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ)
    (Z₀ : X → Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ)
    (u : X → ℝ → SliceState L κ ν) (v : X) (t : ℝ) (e : Labels (Fin L) κ ν) :=
  let σ := Tuple.sort (Z₀ v)
  activeSpeed γ H₀ φ w (starts Z₀ σ) Y S τ (branch u σ) v t ((swapLabel κ ν σ).symm e)

variable {J F : ℝ}
namespace MeanBounds
variable (h : MeanBounds γ ρ d H B J F) (hr : SpeedRange γ ρ d C K D)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (hz : Continuous Z₀) (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ)
    (hu : Continuous (Function.uncurry u)) (hm : ∀ v t, positiveTotal (u v t).2.1 ≤ B)
include h hr hg hc hφ hw hz hu hm


theorem freeVolterra :
    Volterra (stateMatrix γ (reference γ)) ρ H (J*B) (F*B)
      (freeMean γ H₀ φ w Z₀ Y S τ u) := by
  have g (σ : Chart L) := h.volterra hr hg hc hφ hw (cont hz σ) Y S τ
    (joint u hu σ) (fun v t => (Rank.total u σ v t).trans_le (hm v t))
  refine ⟨hr.radius.le,(mul_pos h.size.1 h.small.1).le,(mul_pos h.lip.1 h.small.1).le,
    h.displacement,h.compression,fun v => (g (Tuple.sort (Z₀ v))).bounded v,
    fun v => (g (Tuple.sort (Z₀ v))).lip v,
    fun v => (g (Tuple.sort (Z₀ v))).measurable v,?_⟩
  intro v A ha hb
  filter_upwards [ae_all_iff.mpr (fun σ => (g σ).stable v A ha hb)] with t ht
  exact Rank.glue (g := fun σ y => meanRHS γ H₀ φ w (starts Z₀ σ) Y S τ
    (branch u σ) y t (A t)) hz ht
    (fun _ _ => flux_tie γ H₀ φ w Y S τ u t (A t))

theorem freeSolve [FirstCountableTopology X] (hH : 0 ≤ H) :
    let p := stateMatrix γ (reference γ)
    let f := freeMean γ H₀ φ w Z₀ Y S τ u
    ∃ U : C(X,MeanPath p ρ H), ∀ v, ∀ t ∈ Icc (0:ℝ) H,
      readMean hH (U v) t = p + ∫ s in (0:ℝ)..t, f v s (readMean hH (U v) s) := by
  have g := h.freeVolterra hr hg hc hφ hw hz Y S τ hu hm
  obtain ⟨U,hU⟩ := g.solve hH
  refine ⟨U,fun v t ht => ?_⟩
  let t' : ↥(Icc (0:ℝ) H) := ⟨t,ht⟩
  have he := congrArg (fun A : MeanPath (stateMatrix γ (reference γ)) ρ H =>
    (A t' : GasMatrix)) (hU v).1.symm
  rw [readMean,projIcc_of_mem hH ht]
  exact he

end MeanBounds



theorem Domain.freePaths [FirstCountableTopology X] (g : Domain γ ρ d u)
    (hr : SpeedRange γ ρ d C K D) (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) (hw : 0 < w)
    (hz : Continuous Z₀) (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ)
    (e : Labels (Fin L) κ ν) {y σ : X → ℝ} (hy : Continuous y) (ht : Continuous σ) :
    ∃ U : C(X,C(↥(Icc (0:ℝ) H),ℝ)), ∀ v t,
      U v t = y v + ∫ s in σ v..(t:ℝ), freeSpeed γ H₀ φ w Z₀ Y S τ u v s e := by
  have h (π : Chart L) := (Rank.domain γ u g π).paths (H := H) hr hg hc hφ hw
    (cont hz π) Y S τ ((swapLabel κ ν π).symm e) hy ht
  choose V hV using h
  have he (v : X) (α β : Chart L) (ha : v ∈ sector Z₀ α) (hb : v ∈ sector Z₀ β) :
      V β v = V α v := by
    ext t
    rw [hV,hV]
    simp only [speed_tie γ H₀ φ w Y S τ u _ e ha hb]
  have hj : Continuous (fun v => V (Tuple.sort (Z₀ v)) v) :=
    continuous_iff_continuousAt.mpr fun v =>
      Rank.glue (g := fun π v => V π v) hz (fun π => (V π).continuous.continuousAt) (he v)
  exact ⟨⟨_,hj⟩,fun v t => hV _ v t⟩


end RateMap
end Glass.Reverse12.Weighted

