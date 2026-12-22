import MeanSolve12
import SolveParam12
import PrimitiveParam12

/-! Feed the solved mean into the same speed and signed mass updates. -/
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

/-- The last component of u is ignored. It is overwritten by the
unique mean. The bounds concern the input box, before any update. -/
structure Coordinates (B H : ℝ) (u : X → ℝ → SliceState L κ ν) (A₀ : ℝ≥0) : Prop where
  joint : Continuous (Function.uncurry u)
  small : ∀ v t, positiveTotal (u v t).2.1 ≤ B
  lip : ∀ v, LipschitzOnWith A₀ (u v) (Icc 0 H)
  plus : ∀ v l, InSpeedBand H .a (fun t => (u v t).1.1 l)
  minus : ∀ v i, InSpeedBand H .d (fun t => (u v t).1.2 i)
  running : ∀ v t, t ∈ Icc (0:ℝ) H →
    (∑ e, runningMass (fun s => max ((u v s).2.1 e) 0) t) ≤ B

theorem replace_lip {f : ℝ → SliceState L κ ν} {a : ℝ → GasMatrix} {K : ℝ≥0}
    (hf : LipschitzOnWith A₀ f (Icc 0 H))
    (ha : LipschitzOnWith K a (Icc 0 H)) :
    LipschitzOnWith (max A₀ K) (fun t => anchorAt (f t) (a t)) (Icc 0 H) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  have h₁ := (hf.weaken (le_max_left A₀ K)).dist_le_mul s hs t ht
  have h₂ := (ha.weaken (le_max_right A₀ K)).dist_le_mul s hs t ht
  rw [Prod.dist_eq,Prod.dist_eq (x := (f s).2),max_le_iff,max_le_iff] at h₁
  unfold anchorAt
  simp only [Prod.dist_eq,max_le_iff]
  exact ⟨by simpa only [Prod.dist_eq,max_le_iff] using h₁.1,h₁.2.1,h₂⟩

namespace Coordinates
variable [FirstCountableTopology X] (g : Coordinates B H u A₀)
    (h : MeanBounds γ ρ d H B W F) (hr : Constants γ ρ d C K D V δ a b)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ) (hH : 0 ≤ H)
include g h hr hg hc hφ hw hH

theorem resolve :
    ∃ (u' : X → ℝ → SliceState L κ ν) (A' : ℝ≥0), Inputs γ ρ d H u' A' ∧
      (∀ v t, (u' v t).1 = (u v t).1 ∧ (u' v t).2.1 = (u v t).2.1) ∧
      ∀ v t, t ∈ Icc (0:ℝ) H → (u' v t).2.2 = stateMatrix γ (reference γ) +
        ∫ s in (0:ℝ)..t, movingFlux γ H₀ φ w (initialCenters u') Y S τ u' v s := by
  have hz : Continuous (initialCenters u) :=
    (g.joint.comp' (f := fun v => (v,(0:ℝ))) (by fun_prop)).fst.fst
  have hv := h.volterra hr.toSpeedRange hg hc hφ hw hz Y S τ g.joint g.small
  obtain ⟨U,he⟩ := h.solve hr.toSpeedRange hg hc hφ hw hz Y S τ g.joint g.small hH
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

/- A single continuous map for each coordinate of the updated acoustic paths
and signed balances. Coordinates share the same solved mean and the same
launch table. The book argument merely fills unused storage slots. -/
namespace Inputs
variable [FirstCountableTopology X] [CompactSpace X] (g : Inputs γ ρ d H u A₀)
    (hr : Constants γ ρ d C K D V δ a b)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < meshWidth 0 N)
    (Y : ν → ℝ) (S : Finset κ) (M : Schedule H N S J)
    (book : X → ℝ → ℝ → CrossingBook (Fin L) κ ν)

include hr hg hc in
theorem updates (n : ℕ) {flags : Fin L → κ → ℝ} (hd : ∀ l i, flags l i = 0 ∨ flags l i = 1)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (r : Fin (10*N) ≃ ν) (hN : 0 < N)
    (e : Labels (Fin L) κ ν) (back : Bool) {initial y σ : X → ℝ}
    (hi : Continuous initial) (hy : Continuous y) (ht : Continuous σ) :
    let G := g.run H₀ hφ hw Y S M.d.time book n
    let Q := fun v z => (meshData γ (G v) H₀ r M hN flags z).book
    ∃ U P : C(X,C(↥(Icc (0:ℝ) H),ℝ)), ∀ v t,
      U v t = clipped H back initial (fun u z => (Q u z).jointRate e) v t ∧
      P v t = y v + ∫ s in σ v..(t:ℝ), (G v).v s e := by
  obtain ⟨U,hU⟩ := (g.trial H₀ hφ hw Y S M.d.time book hr hg hc n).mass_map
    hg hc hr.calibrated hd hf r M hN e back hi
  obtain ⟨P,hP⟩ := g.toDomain.paths (H := H) hr.toSpeedRange hg hc hφ hw
    g.centers Y S M.d.time e hy ht
  exact ⟨U,P,fun v t => ⟨hU v t,hP v t⟩⟩

end Inputs


end RateMap
end Glass.Reverse12.Weighted

