import AnchorFlux12
import MovingFlux12
import Volterra12

/-! The actual reconstruction of the time-dependent mean for fixed signed trial paths. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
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


def meanRHS (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ)
    (Z₀ : X → Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ)
    (u : X → ℝ → SliceState L κ ν) (v : X) (t : ℝ) (A : GasMatrix) :=
  sliceFlux γ H₀ φ w (Z₀ v) Y S τ t (pattern H₀ w (Z₀ v) t) t (anchorAt (u v t) A)

def SizeConstant (γ ρ d J : ℝ) : Prop :=
  0 < J ∧ ∀ {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    {H₀ φ : ℝ → ℝ} {w : ℝ}, IsCutProfile H₀ → IsLeafKernel φ → 0 < w →
    ∀ (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ)
    (a : ℝ) (P : CutPattern L) (t : ℝ) (v : SliceState L κ ν),
      positiveTotal v.2.1 ≤ d →
      v.2.2 ∈ closedBall (stateMatrix γ (reference γ)) ρ →
      ‖sliceFlux γ H₀ φ w Z Y S τ a P t v‖ ≤ J * positiveTotal v.2.1

structure MeanBounds (γ ρ d H B J F : ℝ) : Prop where
  size : SizeConstant γ ρ d J
  lip : FluxConstant γ ρ d F
  small : B ∈ Ioc (0:ℝ) d
  displacement : J*B*H ≤ ρ
  compression : F*B*H ≤ 1/2

theorem mean_bounds (hr : SpeedRange γ ρ d C K D) (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ B J F, MeanBounds γ ρ d H B J F := by
  obtain ⟨J,hJ,hsize⟩ := hr.flux_size hg
  obtain ⟨F,hF⟩ := anchor_flux hr hg
  have hf := hF.1
  have hd := hr.mass
  have hp := hr.radius
  let B := min d (min (ρ/(J*(H+1))) ((1/2)/(F*(H+1))))
  have hb : 0 < B := by unfold B; positivity
  have haux (a C : ℝ) (ha : 0 < a) (h : B ≤ C/(a*(H+1))) : a*B*H ≤ C := by
    have h₁ := (le_div_iff₀ (by positivity : 0 < a*(H+1))).mp h
    exact (mul_le_mul_of_nonneg_left (by linarith : H ≤ H+1)
      (mul_pos ha hb).le).trans (by rw [mul_comm a, mul_assoc]; exact h₁)
  exact ⟨B,J,F,⟨hJ,hsize⟩,hF,⟨hb,min_le_left _ _⟩,
    haux J ρ hJ ((min_le_right _ _).trans (min_le_left _ _)),
    haux F (1/2) hf ((min_le_right _ _).trans (min_le_right _ _))⟩

variable {J F : ℝ}

theorem anchor_domain (hu : Continuous (Function.uncurry u))
    (hm : ∀ v t, positiveTotal (u v t).2.1 ≤ d)
    (A : ℝ → GasMatrix) (ha : Continuous A)
    (hb : ∀ t, A t ∈ closedBall (stateMatrix γ (reference γ)) ρ) :
    Domain γ ρ d (fun v t => anchorAt (u v t) (A t)) :=
  ⟨hu.fst.prodMk (hu.snd.fst.prodMk (ha.comp continuous_snd)),hm,fun _ => hb⟩

namespace MeanBounds
variable (h : MeanBounds γ ρ d H B J F) (hr : SpeedRange γ ρ d C K D)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (hz : Continuous Z₀) (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ)
    (hu : Continuous (Function.uncurry u)) (hm : ∀ v t, positiveTotal (u v t).2.1 ≤ B)
include h hr hg hc hφ hw hz hu hm

theorem volterra :
    Volterra (stateMatrix γ (reference γ)) ρ H (J*B) (F*B)
      (meanRHS γ H₀ φ w Z₀ Y S τ u) := by
  have hs (v t) := (hm v t).trans h.small.2
  refine ⟨hr.radius.le,(mul_pos h.size.1 h.small.1).le,(mul_pos h.lip.1 h.small.1).le,
    h.displacement,h.compression,?_,?_,?_,?_⟩
  · intro v t A ha
    exact (h.size.2 hc hφ hw (Z₀ v) Y S τ t (pattern H₀ w (Z₀ v) t) t
      (anchorAt (u v t) A) (hs v t) ha).trans (mul_le_mul_of_nonneg_left (hm v t) h.size.1.le)
  · intro v t A ha A' ha'
    exact (h.lip.2 hc hφ hw (Z₀ v) Y S τ t (pattern H₀ w (Z₀ v) t) t (u v t)
      (hs v t) A ha A' ha').trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hm v t) h.lip.1.le) (norm_nonneg _))
  · intro v A ha hb
    exact ((anchor_domain hu hs A ha hb).flux_measurable hr hg hc hφ hw Z₀ Y S τ v).stronglyMeasurable
  · intro v A ha hb
    exact (anchor_domain hu hs A ha hb).flux_stable hr hg hc hφ hw hz Y S τ v

theorem solve [FirstCountableTopology X] (hH : 0 ≤ H) :
    let p := stateMatrix γ (reference γ)
    let f := meanRHS γ H₀ φ w Z₀ Y S τ u
    ∃ U : C(X,MeanPath p ρ H), ∀ v, ∀ t ∈ Icc (0:ℝ) H,
      readMean hH (U v) t = p + ∫ s in (0:ℝ)..t, f v s (readMean hH (U v) s) := by
  have g := h.volterra hr hg hc hφ hw hz Y S τ hu hm
  obtain ⟨U,hU⟩ := g.solve hH
  refine ⟨U,fun v t ht => ?_⟩
  let t' : ↥(Icc (0:ℝ) H) := ⟨t,ht⟩
  have he := congrArg (fun A : MeanPath (stateMatrix γ (reference γ)) ρ H =>
    (A t' : GasMatrix)) (hU v).1.symm
  rw [readMean,projIcc_of_mem hH ht]
  exact he

end MeanBounds


end RateMap
end Glass.Reverse12.Weighted

