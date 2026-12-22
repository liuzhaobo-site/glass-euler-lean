import BoxMove12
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

abbrev order (u : X → ℝ → SliceState L κ (Tags N)) (v : X) :=
  Tuple.sort (initialCenters u v)

/-- The same trial, with the assignment and bookkeeping columns now filled in. -/
def run (v : X) : MeshRun (Fin L) κ (Tags N) N 0 H :=
  let σ := order u v
  { (g.inputs.reindex σ).run H₀ hφ (mesh_width_pos 0 hN)
      (meshCenter N) S M.d.time (fun _ => q) 0 v with
    τ := fun l => o.time (la (σ l)) v
    y := fun l => o.place (la (σ l)) v }

theorem rows (z : ℝ × ℝ) :
    meshData γ (g.run hφ q v) H₀ (Equiv.refl _) (ranked M (order u v)) hN
      (flags ∘ order u v) z = localData γ H₀ φ M hN flags u (order u v) v z :=
  g.inputs.rank_run H₀ hφ (mesh_width_pos 0 hN) M hN flags (fun _ => q) 0 (order u v) v z

theorem register (hc : IsCutProfile H₀)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S)) (v : X) :
    ∃ q, ∀ z : ℝ × ℝ, ((g.run hφ q v).P z.1 z.2).rate =
      (meshData γ (g.run hφ q v) H₀ (Equiv.refl _) (ranked M (order u v))
        hN (flags ∘ order u v) z).book.jointRate := by
  let q₀ := fun (_ _ : ℝ) => Classical.choice (storage M hH hN)
  obtain ⟨q,hq⟩ := representative_exists (γ := γ) (F := g.run hφ q₀ v)
    hc hH hN hf (flags ∘ order u v) (Equiv.refl _) (ranked M (order u v))
  refine ⟨q,fun z => ?_⟩
  rw [g.rows hφ q]
  have hk := hq z
  rw [g.rows hφ q₀] at hk
  exact hk

include g in
theorem coord (hv : move v = p v) (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
    (∀ l, (u v t).1.1 l = nextPath γ H₀ φ M u o v (la l) t) ∧
    (∀ i, (u v t).1.2 i = nextPath γ H₀ φ M u o v (ld i) t) ∧
    ∀ e, max ((u v t).2.1 e) 0 = nextMass γ H₀ φ M hN flags u initial v e t := by
  rw [(g.same v t).1,(g.same v t).2]
  simp only [readBox,slab,projIcc_of_mem hH.le ht,← hv]
  refine ⟨(g.acoustic v ⟨t,ht⟩).1,(g.acoustic v ⟨t,ht⟩).2,fun e => ?_⟩
  exact (max_eq_left (((move v).property.2.1 e).1 ⟨t,ht⟩).1).trans (g.mass v e ⟨t,ht⟩)

theorem budget (hv : move v = p v) (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
    let F := g.run hφ q v
    bandsMass F.a F.d F.k t ≤ 4*b := by
  let π := swapLabel κ (Tags N) (order u v)
  have hr : (∑ e, runningMass (fun s => max ((u v s).2.1 (π e)) 0) t) ≤ 4*b := by
    rw [Equiv.sum_comp π (fun e => runningMass (fun s => max ((u v s).2.1 e) 0) t)]
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (g.cost v t ht)
    intro e _
    unfold runningMass
    apply congrArg sSup
    exact Set.image_congr fun s hs => (g.coord hv s (Icc_subset_Icc_right ht.2 hs)).2.2 e
  simp only [Fintype.sum_sum_type] at hr
  exact hr

theorem rates (hv : move v = p v) (e : Slots L κ N)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
    let σ := order u v
    let π := swapLabel κ (Tags N) σ
    let F := g.run hφ q v
    trialMass F e t = clipped H (backward (labels J σ) e)
      (fun _ : Unit => initial (π e) v)
      (fun _ z => (meshData γ F H₀ (Equiv.refl _) (ranked M σ)
        hN (flags ∘ σ) z).book.jointRate e) () t := by
  intro σ π F
  have he : trialMass F e t = max ((u v t).2.1 (π e)) 0 := by
    rcases e with ((l|i)|k) <;> rfl
  have hb : backward (labels J σ) e = backward J (π e) := by
    rcases e with ((l|i)|k)
    · change decide (l ∈ labels J σ) = decide (σ l ∈ J)
      simp [labels]
    · rfl
    rfl
  have hq : (swapLabel κ (Tags N) (Tuple.sort (initialCenters u v))).symm (π e) = e :=
    π.symm_apply_apply _
  have hr (z) : meshData γ F H₀ (Equiv.refl _) (ranked M σ) hN
      (flags ∘ σ) z = localData γ H₀ φ M hN flags u (Tuple.sort (initialCenters u v)) v z :=
    g.rows hφ q z
  rw [he,(g.coord hv t ht).2.2,hb]
  simp only [nextMass,clipped,charge,hq,hr]

theorem speeds (s : ℝ) (e : Slots L κ N) :
    freeSpeed γ H₀ φ (meshWidth 0 N) (initialCenters u) (meshCenter N) S M.d.time u v s
       (swapLabel κ (Tags N) (order u v) e) = (g.run hφ q v).v s e := by
  simp only [freeSpeed]
  rw [show (swapLabel κ (Tags N) (Tuple.sort (initialCenters u v))).symm
      (swapLabel κ (Tags N) (order u v) e) = e from (swapLabel κ (Tags N) (order u v)).symm_apply_apply e]
  rfl

end Moved

namespace Moved
variable (g : Moved γ ρ d b H₀ φ M hH hN flags initial o p move u A₀)
    (hφ : IsLeafKernel φ) (q : ℝ → ℝ → CrossingBook (Fin L) κ (Tags N))

theorem readout (s : ℝ) :
    let F := g.run hφ q v
    let r := readBox hH.le p v s
    let σ := order u v
    F.U s = freeProfile γ H₀ φ (meshWidth 0 N) (initialCenters u) (meshCenter N) S u v s ∧
    (∀ l, F.a.X l s = r.1.1 (σ l)) ∧ (∀ i, F.d.X i s = r.1.2 i) ∧
    (∀ l, F.a.m l s = r.2.1 (la (σ l))) := by
  intro F r σ
  have he := g.same v s
  refine ⟨rfl,fun l => ?_,fun i => ?_,fun l => ?_⟩
  · exact congrArg (fun z => z.1 (σ l)) he.1
  · exact congrArg (fun z => z.2 i) he.1
  have ha : 0 ≤ r.2.1 (la (σ l)) :=
    (((p v).property.2.1 (la (σ l))).1 (projIcc 0 H hH.le s)).1
  exact (congrArg (fun z => max (z (la (σ l))) 0) he.2).trans (max_eq_left ha)

theorem facts [CompactSpace X] {E : ℝ}
    (hr : Constants γ ρ d C K D V δ a E) (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hq : D * (K * (C*d + ρ) + d + d) ≤ 1/4) :
    let F := g.run hφ q v
    F.Observables γ ∧ MeshGenerators γ F H₀ S ∧ Monotone (fun i => F.a.X i 0) ∧
    (∀ s l, |F.v s (la l) - 1| ≤ 1/4) ∧ ∀ s i, |F.v s (ld i) + 1| ≤ 1/4 := by
  intro F
  let σ := order u v
  have ht := (g.inputs.reindex σ).trial H₀ hφ (mesh_width_pos 0 hN) (meshCenter N)
    S M.d.time (fun _ => q) hr hg hc 0
  obtain ⟨_,hl,hi⟩ := g.inputs.toDomain.freeQuarter hr.toSpeedRange hg hq hc hφ
    (mesh_width_pos 0 hN) (initialCenters u) (meshCenter N) S M.d.time v
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := ht.observables v
  refine ⟨⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩,⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩,
    Tuple.monotone_sort (initialCenters u v),fun s l => ?_,fun s i => ?_⟩
  · rw [← g.speeds hφ q s (la l)]
    exact hl _ _
  rw [← g.speeds hφ q s (ld i)]
  exact hi _ _

theorem slice {E : ℝ} (hr : Constants γ ρ d C K D V δ a E)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (t : ℝ) (ht : t ∈ Ico (0:ℝ) H) :
    Slice γ V (baseH γ) δ (g.run hφ q v) t := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := (g.inputs.reindex (order u v)).valid
    H₀ hφ (mesh_width_pos 0 hN) (meshCenter N) S M.d.time (fun _ => q) hr hg hc 0 v ht
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩

end Moved


end RateMap
end Glass.Reverse12.Weighted

