import MovedRun12
import AnchorMotion12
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
    




open Rank
variable {ρ d C K D : ℝ} {A₀ : ℝ≥0} {J : Finset (Fin L)}
    {u : X → ℝ → SliceState L κ (Tags N)}




variable {R : ℝ≥0}

variable {p move : X → ↥(box L κ (Tags N) H (8*b) R)}
    {o : Start L κ N X H} {initial : Slots L κ N → X → ℝ}
    {M : Schedule H N S J} {hH : 0 < H} {hN : 0 < N} {flags : Fin L → κ → ℝ}
    {v : X}

namespace Moved
variable (g : Moved γ ρ d b H₀ φ M hH hN flags initial o p move u A₀)
    (hφ : IsLeafKernel φ) (q : ℝ → ℝ → CrossingBook (Fin L) κ (Tags N))


theorem motion (hr : SpeedRange γ ρ d C K D) (hg : 1 < γ) (hc : IsCutProfile H₀) :
    let F := g.run hφ q v
    BookMotion F.a F.d F.k γ (reference γ) F.U F.A F.v F.m F.R := by
  exact (g.inputs.reindex (order u v)).motion H₀ hφ (mesh_width_pos 0 hN) (meshCenter N)
    S M.d.time (fun _ => q) v hr hg hc hH.le (g.mean v)

theorem continuous (hr : SpeedRange γ ρ d C K D) (hg : 1 < γ) (hc : IsCutProfile H₀) :
    Continuous (Function.uncurry (g.run hφ q v).U) := by
  let σ := order u v
  let z := initialCenters (branch u σ) v
  let G := g.inputs.reindex σ
  let f := fun t : ℝ × ℝ => ((z,t.1,branch u σ v t.1),t.2)
  have hu := G.joint.comp' (f := fun t : ℝ × ℝ => (v,t.1)) (by fun_prop)
  have hf : Continuous f := (continuous_const.prodMk (continuous_fst.prodMk hu)).prodMk
    continuous_snd
  exact (hr.continuousOn (L := L) hg hc hφ (mesh_width_pos 0 hN)
    (meshCenter N) S le_rfl).comp_continuous (f := f) hf (fun t =>
      ⟨⟨G.small v t.1,G.anchor v t.1⟩,mem_univ _⟩)

theorem ordinary :
    let F := g.run hφ q v
    ∀ i ∉ S, ∀ᵐ t ∂volume.restrict (Icc (M.d.time i) H),
      F.v t (ld i) = -acousticC γ (Real.log (pressure γ (F.U t (F.d.X i t))))
        (entropy γ (F.U t (F.d.X i t))) := by
  intro F i hi
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact rightVelocity_ordinary γ H₀ φ (meshWidth 0 N) (initialCenters u v ∘ order u v)
    (meshCenter N) (τ := M.d.time) t (branch u (order u v) v t) hi ht.1

theorem path (hv : move v = p v)
    (ha : ∀ j : LaunchSlot H N, o.time (la (M.a j)) v = launchTime j.1 ∧
      o.place (la (M.a j)) v = launchCenter N j.2)
    (hd : ∀ i, o.time (ld i) v = M.d.time i)
    (ho : ∀ i ∉ S, o.place (ld i) v = M.d.center i) :
    PathUpdates γ (g.run hφ q v) (ranked M (order u v)) := by
  let σ := order u v
  let F := g.run hφ q v
  refine ⟨fun l => o.interval (la (σ l)) v,?_,?_,?_,?_,?_⟩
  · intro j
    change o.time (la (σ (σ.symm (M.a j)))) v = _ ∧ o.place (la (σ (σ.symm (M.a j)))) v = _
    rw [σ.apply_symm_apply]
    exact ha j
  · intro l t ht
    have he : F.a.X l t = nextPath γ H₀ φ M u o v (swapLabel κ (Tags N) (order u v) (la l)) t :=
      (g.coord hv t ht).1 (σ l)
    simp only [nextPath,fun s => g.speeds hφ q (v := v) s (la l)] at he
    exact he
  · intro i t ht
    have h (s : ℝ) (hs : s ∈ Icc 0 H) :
        F.d.X i s = o.place (ld i) v + ∫ r in M.d.time i..s, F.v r (ld i) := by
      have he := (g.coord hv s hs).2.1 i
      have hv' (t) : freeSpeed γ H₀ φ (meshWidth 0 N) (initialCenters u) (meshCenter N)
          S M.d.time u v t (ld i) = F.v t (ld i) := g.speeds hφ q t (ld i)
      simp only [nextPath,hd,hv'] at he
      exact he
    have h₀ : (if i ∈ S then F.d.X i 0 else M.d.center i) = o.place (ld i) v := by
      split
      · rename_i hi
        rw [h 0 (left_mem_Icc.mpr hH.le)]
        simp [LaunchTable.time,hi]
      exact (ho i ‹_›).symm
    exact (h t ht).trans (congrArg (· + ∫ r in M.d.time i..t, F.v r (ld i)) h₀.symm)
  · intro i hi t ht
    change rightVelocity γ H₀ φ (meshWidth 0 N) (initialCenters u v ∘ σ) (meshCenter N)
      S M.d.time t t (branch u σ v t) i = _
    rw [rightVelocity,ite_eq_right hi,ite_eq_left (show t < M.d.time i from ht.2)]
  intro i
  exact Eventually.of_forall fun t => rightVelocity_principal γ H₀ φ (meshWidth 0 N)
    (initialCenters u v ∘ σ) (meshCenter N) M.d.time t t (branch u σ v t) i.property

theorem shapes (hs : meshWidth 0 N ≤ (1:ℝ)/16) (hk : ∀ k, (g.run hφ q v).k.m k 0 = 0)
    (hp : PathUpdates γ (g.run hφ q v) (ranked M (order u v)))
    (hb : let F := g.run hφ q v; BookMotion F.a F.d F.k γ (reference γ) F.U F.A F.v F.m F.R)
    (ho : (g.run hφ q v).Observables γ)
    (hl : ∀ t l, |(g.run hφ q v).v t (la l) - 1| ≤ 1/4)
    (hr : ∀ t i, |(g.run hφ q v).v t (ld i) + 1| ≤ 1/4) :
    let F := g.run hφ q v
    Shapes F.a F.d F.k (meshCenter N) φ (meshWidth 0 N) := by
  intro F
  have hf := hp.flow hH.le (mesh_width_pos 0 hN) ho hb
  unfold dx at hf
  rw [restrict_Ioo_eq_restrict_Icc] at hf
  refine ⟨hφ,⟨mesh_width_pos 0 hN,hs⟩,fun l => ⟨?_,rfl⟩,fun i => ⟨?_,rfl⟩,
    fun k => ⟨hk k,rfl,fun _ _ => rfl⟩⟩
  · filter_upwards [hf] with t ht
    exact ⟨F.v t (la l),by rw [← sub_eq_add_neg]; exact (hl t l).trans_lt (by norm_num),ht.1 l⟩
  filter_upwards [hf] with t ht
  exact ⟨F.v t (ld i),(hr t i).trans_lt (by norm_num),ht.2 i⟩

end Moved



end RateMap
end Glass.Reverse12.Weighted

