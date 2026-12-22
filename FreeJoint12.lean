import ReverseBudget12
import FreeResolve12
import FreeMass12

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

variable {W F : ℝ}

omit [Fintype κ] in
/-- The old crossing-book field is not consulted by `meshData`.
The actual averaged row and all rates are computed by `Rank.localData`. -/
theorem storage (M : Schedule H N S J) (hH : 0 < H) (hN : 0 < N) :
    Nonempty (CrossingBook (Fin L) κ (Tags N)) :=
  let b : LaunchSlot H N := (⟨0,Nat.ceil_pos.mpr (div_pos hH (mesh_width_pos 0 hN))⟩,
    ⟨0,by omega⟩)
  ⟨⟨0,⟨0,by omega⟩,fun _ => M.a b,0,0,0,0,0,0,0⟩⟩

theorem Coordinates.common [FirstCountableTopology X] [CompactSpace X]
    (g : Coordinates B H u A₀)
    (h : MeanBounds γ ρ d H B W F) (hr : Constants γ ρ d C K D V δ a b)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (hH : 0 < H) (M : Schedule H N S J) (hN : 0 < N) (flags : Fin L → κ → ℝ)
    (hd : ∀ l i, flags l i = 0 ∨ flags l i = 1)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S)) :
    ∃ (u' : X → ℝ → SliceState L κ (Tags N)) (A' : ℝ≥0), Inputs γ ρ d H u' A' ∧
      (∀ v t, (u' v t).1 = (u v t).1 ∧ (u' v t).2.1 = (u v t).2.1) ∧
      (∀ v t, t ∈ Icc (0:ℝ) H → (u' v t).2.2 = stateMatrix γ (reference γ) +
        ∫ s in (0:ℝ)..t, freeMean γ H₀ φ (meshWidth 0 N) (initialCenters u')
          (meshCenter N) S M.d.time u' v s (u' v s).2.2) ∧
      ∀ (e : Labels (Fin L) κ (Tags N)) (back : Bool) (initial y σ : X → ℝ),
      Continuous initial → Continuous y → Continuous σ →
      ∃ U P : C(X,C(↥(Icc (0:ℝ) H),ℝ)), ∀ v t,
        U v t = clipped H back initial
          (fun z => charge γ H₀ φ M hN flags u' e (Tuple.sort (initialCenters u' z)) z) v t ∧
        P v t = y v + ∫ s in σ v..(t:ℝ), freeSpeed γ H₀ φ (meshWidth 0 N)
          (initialCenters u') (meshCenter N) S M.d.time u' v s e := by
  have hw := mesh_width_pos 0 hN
  obtain ⟨u',A',G,he,hm⟩ := g.freeResolve h hr hg hc hφ hw (meshCenter N) S M.d.time hH.le
  refine ⟨u',A',G,he,hm,?_⟩
  intro e back initial y σ hi hy ht
  obtain ⟨U,hU⟩ := G.freeMass H₀ hφ hw M hN flags (fun _ _ _ => Classical.choice (storage M hH hN))
    hr hg hc hd hf 0 e back hi
  obtain ⟨P,hP⟩ := G.toDomain.freePaths (H := H) hr.toSpeedRange hg hc hφ hw
    G.centers (meshCenter N) S M.d.time e hy ht
  exact ⟨U,P,fun v t => ⟨hU v t,hP v t⟩⟩


theorem Inputs.freeBudget [CompactSpace X] (g : Inputs γ ρ d H u A₀)
    (hr : Constants γ ρ d C K D V δ a b)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (hH : 0 < H) (M : Schedule H N S J) (hN : 0 < N) (flags : Fin L → κ → ℝ)
    (hd : ∀ l i, flags l i = 0 ∨ flags l i = 1)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (v : X) (ht : t ∈ Icc (0:ℝ) H)
    (htotal : (∑ e, runningMass (fun s => max ((u v s).2.1 e) 0) H) ≤ 2*T)
    (initial : Labels (Fin L) κ (Tags N) → X → ℝ) (hi : ∀ e, 0 ≤ initial e v)
    (hseed : (∑ e, initial e v) ≤ T)
    (hcost : 24 * spendCoeff (baseH γ) b * T^2 ≤ T)
    (back : Labels (Fin L) κ (Tags N) → Bool) :
    (∑ e, runningMass (clipped H (back e) (initial e)
      (fun y => charge γ H₀ φ M hN flags u e (Tuple.sort (initialCenters u y)) y) v) t) ≤
      2*T := by
  let σ := Tuple.sort (initialCenters u v)
  let π := swapLabel κ (Tags N) σ
  let hw := mesh_width_pos 0 hN
  let book := fun (_ : X) (_ _ : ℝ) => Classical.choice (storage M hH hN)
  let G := (g.reindex σ).run H₀ hφ hw (meshCenter N) S M.d.time book 0
  have hrun : (∑ e, runningMass (fun s => max ((branch u σ v s).2.1 e) 0) H) ≤ 2*T :=
    (Equiv.sum_comp π (fun e => runningMass (fun s => max ((u v s).2.1 e) 0) H)).trans_le htotal
  have hB : bandsMass (G v).a (G v).d (G v).k H ≤ 2*T := by
    simp only [Fintype.sum_sum_type] at hrun
    exact hrun
  have hdata := (g.reindex σ).trial H₀ hφ hw (meshCenter N) S M.d.time book hr hg hc 0
  have h := hdata.update_mass (D := flags ∘ σ) hg hc hr.calibrated
    (fun l i => hd (σ l) i) hf (Equiv.refl _) (ranked M σ) hN v ht hB
    (initial ∘ π) (fun e => hi (π e)) (back ∘ π)
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · symm
    refine Fintype.sum_equiv π _ _ fun e => ?_
    have he (z : ℝ × ℝ) := g.rank_run H₀ hφ hw M hN flags book 0 σ v z
    dsimp only at he
    have he' : (swapLabel κ (Tags N) (Tuple.sort (initialCenters u v))).symm (π e) = e :=
      π.symm_apply_apply e
    apply congrArg (fun f => runningMass f t)
    funext s
    simp only [he,clipped,Function.comp_apply,charge,he',σ]
  · simp only [Function.comp_apply]
    rw [Equiv.sum_comp π (fun e => initial e v),two_mul]
    exact add_le_add hseed hcost

end RateMap
end Glass.Reverse12.Weighted

