import Paper.Sections.InitialOutput
import Paper.Sections.EntropyPrimitive
import Paper.Sections.StationarySlice
import Paper.Sections.MeshStationary
import Paper.Sections.ReverseTarget

/-! From the stationary matrix equation on the open physical interval and
the designated output in generation zero to the endpoint of Lemma 6.1. -/
noncomputable section
open Real Set MeasureTheory
open scoped Matrix.Norms.Operator ContDiff
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ c b C : ℝ} {k : ℕ} {w : Weights k c b} {U : Profile}
  {Z : ℝ → GasMatrix} {Q : ℝ → ℝ}

theorem reverse_endpoint (hg : 1 < γ) (hp : ∀ x ∈ Ioo 0 1, Physical γ (U x))
    (hz : ∀ x ∈ Ioo 0 1, Z x = stateMatrix γ (U x))
    (hd : ∀ x ∈ Ioo 0 1, HasDerivAt Z (Z x * (Q x • gasGenerator γ 0 (-1) 0)) x)
    (hc : ContDiff ℝ ∞ Q) (hn : ∀ t, 0 ≤ Q t)
    (hs : Function.support Q ⊆ Ioo (-(1:ℝ)/4) (5/4))
    (hm : (∫ t : ℝ, Q t) ≤ C*b^6)
    (hw : ∀ i : Fin (10*k), ∀ x ∈ meshCell 0 k i.val, x ∈ Ioo 0 1 →
      w.val i / meshWidth 0 k ≤ Q x) : ReverseEndpoint γ C b w U := by
  let u : ℝ := 1/2
  let S₀ := entropy γ (U u) + ∫ t in (0:ℝ)..u, Q t
  have hpos : u ∈ Ioo (0:ℝ) 1 := by norm_num [u]
  have hval : entropy γ (U u) = entropyPrimitive S₀ Q u := by
    simp [entropyPrimitive,S₀]
  obtain ⟨q,v,h⟩ := stationary_slice_anchor hg hp hz hd hpos hval
    (fun x _ => entropyPrimitive_deriv S₀ hc.continuous x)
  exact reverseEndpoint_of_primitive S₀ (q := q) (v := v) hc hn hs hm hw
    (ae_restrict_of_forall_mem measurableSet_Ioo h)

theorem endpoint_from_cells {φ : ℝ → ℝ} {h A K H : ℝ}
    {m R B : Fin (10*k) → ℝ → ℝ}
    (hg : 1 < γ) (hh : 0 < h) (hA : 0 < A) (hc : 0 < c) (hb : 0 < b)
    (hs : c ≤ (amountCoeff γ h A K)^2) (hk : 2 ≤ k) (hφ : IsLeafKernel φ)
    (hp : ∀ x ∈ Ioo 0 1, Physical γ (U x))
    (hz : ∀ x ∈ Ioo 0 1, Z x = stateMatrix γ (U x))
    (hd : ∀ x ∈ Ioo 0 1, HasDerivAt Z (Z x *
      (meshStationary k φ (fun i => m i H) x • gasGenerator γ 0 (-1) 0)) x)
    (hpos : ∀ i, 0 ≤ m i H) (htotal : (∑ i, m i H) ≤ C*b^6)
    (hm : ∀ i, StationaryBalance K H (m i) (R i) (B i))
    (hcell : ∀ i : Fin (10*k), ∃ τ X Y ma md,
      CellCrossing γ h A (exp (-K)) (scaledTarget w.val (generationMass c b 0) i)
        b H ((meshWidth 0 k)^5) ((meshWidth 0 k)^5) (meshWidth 0 k)
        (meshCenter k i) τ φ X Y ma md (B i)) :
    ReverseEndpoint γ C b w U := by
  obtain ⟨hc',hn,hsp,_,he⟩ := meshStationary_spec (m := fun i => m i H) hφ hk hpos
  refine reverse_endpoint hg hp hz hd hc' hn ((subset_closure).trans hsp) (he.trans_le htotal) ?_
  intro i x hxi _
  obtain ⟨τ,X,Y,ma,md,hcross⟩ := hcell i
  have hk' : 0 < k := by omega
  have hl := initial_output hg hh hA hc hb hs (fun j => (w.property.1 j).1)
    w.property.2 i hφ (mesh_width_pos 0 hk') (meshCenter_dist hk' i hxi) hcross (hm i)
  exact hl.trans (meshStationary_single (m := fun i => m i H) hφ hk' hpos i x)

end Glass

