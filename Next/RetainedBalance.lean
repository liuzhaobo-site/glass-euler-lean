import Next.DropBalance
import Next.VertexCut

open Finset
namespace Glass

/-- One departing edge per vertex, with zero modulus at stops. -/
theorem retained_balance {γ R : ℝ} (hg : 1 < γ) (hR : R ≤ 1/2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (dst : ι → ι) (l t : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (ht : ∀ i, 0 < l i → t i < t (dst i))
    (hb : (∑ i, max (l i - inFlow dst l i) 0) ≤ R) :
    (∑ i, |jump γ (l i) - inFlow dst (jump γ ∘ l) i|) ≤ 4*shockCoeff γ * R^3 := by
  have hp := shockCoeff_pos hg
  have hD : 0 ≤ 2*shockCoeff γ*R^2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  refine (balanced_drops l (inFlow dst l) (jump γ ∘ l) (inFlow dst (jump γ ∘ l))
    (inFlow_sum dst l).symm (inFlow_sum dst _).symm hD ?_).trans ?_
  · intro i
    obtain ⟨hi,hi'⟩ := vertex_cut dst l t hl ht i
    exact jump_drop hg hR (univ.filter (fun j => dst j = i)) l
      (fun j _ => hl j) (hi.trans hb) (hl i) (hi'.trans hb)
  · exact (mul_le_mul_of_nonneg_left hb (mul_nonneg zero_le_two hD)).trans_eq (by ring)

end Glass

