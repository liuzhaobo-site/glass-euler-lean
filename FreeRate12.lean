import MeshRate12
import Next.StateSwap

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
    




/-- Covariance is tested only on the primitives entering each solve.
In particular neither payer allocation nor the contact load is fixed by a choice of rank. -/
structure Reindex (π : Equiv.Perm (Fin L)) (p q : Data L κ ν) : Prop where
  pay : ∀ l, q.u l = p.u (π l)
  send : ∀ i, q.w i = p.w i
  dest : q.dest = p.dest
  flag : ∀ l i, q.D l i = p.D (π l) i
  columns : ∀ i, q.col i = p.col (swapLabel κ ν π i)
  loadAD : ∀ l i, q.Tad l i = p.Tad (π l) i
  loadAK : ∀ l r, q.Tak l r = p.Tak (π l) r
  loadKD : ∀ r i, q.Tkd r i = p.Tkd r i

namespace Reindex
variable {π : Equiv.Perm (Fin L)} {p q : Data L κ ν} (h : Reindex π p q)
include h

omit [Fintype ν] in
theorem meanD : q.starD = p.starD := by
  simp only [Data.starD,h.send,h.columns,swapLabel_ld]

omit [Fintype κ] [Fintype ν] in
theorem meanA : q.starA = p.starA := by
  simp only [Data.starA,h.pay,h.columns,swapLabel_la]
  exact Equiv.sum_comp π fun i => p.u i • p.col (la i)

omit [Fintype ν] in
theorem ad (l : Fin L) (i : κ) : q.ad l i = p.ad (π l) i := by
  simp only [Data.ad,h.flag,h.columns,swapLabel_la,swapLabel_ld,swapLabel_lk,h.dest,h.meanD,h.loadAD]

omit [Fintype ν] in
theorem ak (l : Fin L) (r : ν) : q.ak l r = p.ak (π l) r := by
  simp only [Data.ak,h.columns,swapLabel_la,swapLabel_lk,h.meanD,h.loadAK]

omit [Fintype κ] [Fintype ν] in
theorem kd (r : ν) (i : κ) : q.kd r i = p.kd r i := by
  simp only [Data.kd,h.columns,swapLabel_ld,swapLabel_lk,h.meanA,h.loadKD]

theorem left (l : Fin L) : q.book.jointRate (la l) = p.book.jointRate (la (π l)) := by
  rw [JointBook.left,JointBook.left]
  simp only [JointBook.amount,JointBook.gain,Data.book,h.pay,h.ad,h.ak,h.kd]

theorem right (i : κ) : q.book.jointRate (ld i) = p.book.jointRate (ld i) := by
  rw [JointBook.right,JointBook.right]
  simp only [JointBook.input,JointBook.birth,Data.book,h.send,h.flag,h.ad,h.ak,h.kd]
  rw [Equiv.sum_comp π (fun l => -(p.D l i * (p.ad l i).flow)),
    Equiv.sum_comp π (fun l => ∑ j, (1 + p.D l j) * (p.ad l j).flow),
    Equiv.sum_comp π (fun l => ∑ r, (p.ak l r).flow)]

theorem fixed (r : ν) : q.book.jointRate (lk r) = p.book.jointRate (lk r) := by
  rw [JointBook.stationary,JointBook.stationary]
  simp only [Data.book,h.dest,h.ad,h.ak,h.kd]
  rw [Equiv.sum_comp π (fun l => ∑ i, (p.ad l i).contact),
    Equiv.sum_comp π (fun l => (p.ak l r).contact)]

theorem rate (e : Labels (Fin L) κ ν) :
    q.book.jointRate e = p.book.jointRate (swapLabel κ ν π e) := by
  rcases e with (l|i)|r
  · exact h.left l
  · exact h.right i
  · exact h.fixed r
end Reindex



namespace Rank
variable {J : Finset (Fin L)} (M : Schedule H N S J) (σ : Equiv.Perm (Fin L))

def labels (J : Finset (Fin L)) (σ : Equiv.Perm (Fin L)) :=
  Finset.univ.filter (fun i => σ i ∈ J)

def unrank (J : Finset (Fin L)) (σ : Equiv.Perm (Fin L)) :
    ↥J ≃ ↥(labels J σ) where
  toFun i := ⟨σ.symm i,by simp [labels,i.property]⟩
  invFun i := ⟨σ i,(Finset.mem_filter.mp i.property).2⟩
  left_inv i := Subtype.ext (σ.apply_symm_apply _)
  right_inv i := Subtype.ext (σ.symm_apply_apply _)

def ranked : Schedule H N S (labels J σ) :=
  ⟨M.d,M.a.trans (unrank J σ)⟩

omit [Fintype κ] in
theorem alloc (j : LaunchBatch H N) (hN : 0 < N) (H₀ : ℝ → ℝ)
    (s x : ℝ) (Y : Fin (Fintype.card S) → ℝ) :
    (ranked M σ).allocAt j hN H₀ s x Y =
      ((M.allocAt j hN H₀ s x Y).1 ∘ σ,(M.allocAt j hN H₀ s x Y).2) := by
  have ha (i l : Fin L) : atomSplit (σ.symm i) l = atomSplit i (σ l) := by
    simp only [atomSplit,σ.symm_apply_eq]
  unfold Schedule.allocAt
  split
  · refine Prod.ext (funext fun i => ?_) rfl
    simp only [Schedule.alloc,sendSplit,Function.comp_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact congrArg (_ * ·) (ha (M.payer j x r) i)
  exact Prod.ext (funext fun i => ha _ i) rfl

omit [Fintype κ] in
theorem routing (hN : 0 < N) (H₀ : ℝ → ℝ) (Y : κ → ℝ → ℝ) (z : ℝ × ℝ) :
    (ranked M σ).routing hN H₀ Y z =
      ((M.routing hN H₀ Y z).1 ∘ σ,(M.routing hN H₀ Y z).2) := by
  unfold Schedule.routing
  split
  · exact alloc M σ _ _ _ _ _ _
  rfl

end Rank


end RateMap
end Glass.Reverse12.Weighted

