import FreeMotion12
import Resolved12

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
    {H γ V T w s t x B : ℝ} {L N n : ℕ}
    {H₀ φ : ℝ → ℝ}

variable {J : Finset (Fin L)}

namespace RateMap
open LeafTable Metric
open scoped NNReal

variable {a b δ : ℝ}

variable {X : Type} [TopologicalSpace X]

variable {ρ d C K D : ℝ} {u : X → ℝ → SliceState L κ ν}

variable {A₀ : ℝ≥0} {F W : ℝ}

namespace Coordinates
variable [FirstCountableTopology X] (g : Coordinates B H u A₀)
    (h : MeanBounds γ ρ d H B W F) (hr : Constants γ ρ d C K D V δ a b)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ) (hH : 0 ≤ H)
include g h hr hg hc hφ hw hH

theorem freeResolve :
    ∃ (u' : X → ℝ → SliceState L κ ν) (A' : ℝ≥0), Inputs γ ρ d H u' A' ∧
      (∀ v t, (u' v t).1 = (u v t).1 ∧ (u' v t).2.1 = (u v t).2.1) ∧
      ∀ v t, t ∈ Icc (0:ℝ) H → (u' v t).2.2 = stateMatrix γ (reference γ) +
        ∫ s in (0:ℝ)..t, freeMean γ H₀ φ w (initialCenters u') Y S τ u' v s (u' v s).2.2 := by
  have hz : Continuous (initialCenters u) :=
    (g.joint.comp' (f := fun v => (v,(0:ℝ))) (by fun_prop)).fst.fst
  have hv := h.freeVolterra hr.toSpeedRange hg hc hφ hw hz Y S τ g.joint g.small
  obtain ⟨U,he⟩ := h.freeSolve hr.toSpeedRange hg hc hφ hw hz Y S τ g.joint g.small hH
  let u' := fun v t => anchorAt (u v t) (readMean hH (U v) t)
  have ha (v : X) : LipschitzOnWith ⟨W*B,hv.size⟩ (readMean hH (U v)) (Icc (0:ℝ) H) :=
    by
      apply LipschitzOnWith.of_dist_le_mul
      intro s hs t ht
      rw [he v s hs,he v t ht]
      exact (hv.rate_lip hH (U v) v).dist_le_mul s t
  have hall : Continuous (fun z : X × ℝ => readMean hH (U z.1) z.2) :=
    continuous_subtype_val.comp (continuous_eval.comp
      ((U.continuous.comp continuous_fst).prodMk ((show Continuous (projIcc 0 H hH) from continuous_projIcc).comp continuous_snd)))
  exact ⟨u',max A₀ ⟨W*B,hv.size⟩,
    ⟨⟨g.joint.fst.prodMk (g.joint.snd.fst.prodMk hall),
      fun v t => (g.small v t).trans h.small.2,fun v t => (U v (projIcc 0 H hH t)).property⟩,
      fun v => replace_lip (g.lip v) (ha v),g.plus,g.minus,
      fun v t ht => (g.running v t ht).trans h.small.2⟩,
    fun _ _ => ⟨rfl,rfl⟩,he⟩

end Coordinates



end RateMap
end Glass.Reverse12.Weighted

