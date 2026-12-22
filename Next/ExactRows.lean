import Next.ReadPairs
import Next.CurrentGeometry
import Next.CurrentControl

/-! §7.3. Correctness of the chosen pairs on the current slice. -/
noncomputable section
open Set Real MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H γ c b V h₀ δ t x : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {F : FieldRun H N n}

theorem ExactPairs.active (hp : ExactPairs γ H₀ hw σ F t x)
    (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hr : meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n)))
    (ht : t ∈ Icc 0 H) (hh : 0 < h₀) (he : BookExistence γ h₀ δ)
    (hf : F.R t = spatialField γ F.a F.d H₀ (meshWidth 0 N) (principalSet H N n) t)
    (ha : (∑ l, F.a.m l t) ≤ 2*V) (hd : (∑ i, F.d.m i t) ≤ 2*V)
    (hm : F.m t = spatialMass F.a F.d H₀ (meshWidth 0 N) (principalSet H N n) t)
    (hδ : 2*V ≤ δ)
    (hz : ColumnControl γ V h₀ (fun y => stateMatrix γ (F.U t y)))
    (hx : stateMatrix γ (F.U t x) 0 0 ∈ Icc (h₀/2) (2*h₀))
    (vad : ∀ l i, F.v t (la l) - F.v t (ld i) ∈ Icc (1/2:ℝ) 3)
    (vak : ∀ l r, F.v t (la l) - F.v t (lk r) ∈ Icc (1/2:ℝ) 3)
    (vkd : ∀ r i, F.v t (lk r) - F.v t (ld i) ∈ Icc (1/2:ℝ) 3) :
    ActiveRows γ F H₀ t x := by
  obtain ⟨j,v,d,hp⟩ := hp
  have hG := routedBook_geometry_slice F hg hc hw hr σ j v d CellPairs.zero ht hf ha hd hm hδ hz hx
  have hu (l r) := cell_correction_field hg hc F.a F.U (N := N) r l t x
  refine chosenPairs_equations (Q := F.P t x) hh he hG hu vad vak vkd ?_ ?_ ?_ ?_
  · rw [hp]
    exact ⟨rfl,rfl,rfl,rfl⟩
  all_goals intro i k; rw [hp]; rfl

end Glass.LeafTable
