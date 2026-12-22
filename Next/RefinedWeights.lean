import Paper.Sections.ReverseTarget
import Paper.Sections.TraceMesh

/-! Align the n gaps between n+1 middle halves with the mesh of Lemma 6.1.
The refinement factor is arbitrary and independent of the trace. -/
noncomputable section
open Set
namespace Glass

variable {n k : ℕ} {c b : ℝ} {E : Type*} [NormedAddCommGroup E]

theorem mesh_refine (n k : ℕ) : meshWidth 0 ((n+1)*k) = meshWidth n k := by
  simp only [meshWidth,Nat.cast_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  congr 1
  ring

theorem cell_refine (n k a : ℕ) : meshCell 0 ((n+1)*k) a = meshCell n k a := by
  simp only [meshCell,meshEdge,mesh_refine]

def refinedIndex (n k : ℕ) : Fin (10*((n+1)*k)) ≃ Fin (10*(n+1)*k) :=
  finCongr (Nat.mul_assoc 10 (n+1) k).symm

def refinedWeights (k : ℕ) (c b : ℝ) (D : Fin n → E) :=
  meshWeights k c b D ∘ refinedIndex n k

theorem refinedWeights_base {D : Fin n → E}
    (hd : BaseWeights n k c b (meshWeights k c b D)) :
    BaseWeights 0 ((n+1)*k) c b (refinedWeights k c b D) := by
  constructor
  · intro i
    rw [mesh_refine]
    exact hd.1 (refinedIndex n k i)
  · exact ((Equiv.sum_comp (refinedIndex n k) (meshWeights k c b D))).trans_le hd.2

theorem refinedWeights_continuous (n k : ℕ) (c b : ℝ) :
    Continuous (fun u : Fin (n+1) → E => refinedWeights k c b (meanJumps u)) :=
  continuous_pi fun i => (continuous_apply (refinedIndex n k i)).comp
    (mesh_means_continuous n k c b)

theorem refined_slope (hk : 0 < k) (hc : 0 < c) (hb : 0 < b)
    {D : Fin n → E} {S : ℝ → ℝ}
    (hs : ∀ i : Fin (10*((n+1)*k)), ∀ x ∈ meshCell 0 ((n+1)*k) i.val, x ∈ Ioo 0 1 →
      refinedWeights k c b D i / meshWidth 0 ((n+1)*k) ≤ -deriv S x)
    (i : Fin n) {x v : ℝ}
    (hx : x ∈ Icc (((i.val:ℝ)+3/4)/(n+1:ℝ)) (((i.val:ℝ)+5/4)/(n+1:ℝ)))
    (hv : v ≤ 4*(n+1:ℝ)*‖D i‖) : v ≤ -2*c*b*deriv S x := by
  refine mesh_slope hk hc hb i hx ?_ hv
  intro r hr hi
  let j := (refinedIndex n k).symm r
  have hj : x ∈ meshCell 0 ((n+1)*k) j.val := by
    rw [cell_refine]
    exact hr
  have h := hs j x hj (hi hr)
  simpa only [mesh_refine,refinedWeights,Function.comp_apply,j,Equiv.apply_symm_apply] using h

end Glass
