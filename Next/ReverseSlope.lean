import Next.RefinedWeights
import Paper.Sections.Interpolate

/-! §6.2. Apply the cellwise estimate in (6.2) on the refined mesh to
the derivative of the smooth interpolation on the entire real line. -/

open Set
open scoped ContDiff
namespace Glass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n k : ℕ} {γ C c b : ℝ} {u : Fin (n+1) → E} {w : Weights ((n+1)*k) c b}

theorem refined_interp_slope (hk : 0 < k) (hc : 0 < c) (hb : 0 < b)
    (hw : w.val = refinedWeights k c b (meanJumps u))
    {S : ℝ → ℝ} (hm : Antitone S)
    (hs : ∀ i : Fin (10*((n+1)*k)), ∀ x ∈ meshCell 0 ((n+1)*k) i.val, x ∈ Ioo 0 1 →
      w.val i / meshWidth 0 ((n+1)*k) ≤ -deriv S x)
    (x : ℝ) : ‖deriv (middleInterp u) x‖ ≤ -2*c*b*deriv S x := by
  have hcell : ∀ r : Fin (10*(n+1)*k), meshCell n k r.val ⊆ Ioo (0:ℝ) 1 →
      ∀ y ∈ meshCell n k r.val, meshWeights k c b (meanJumps u) r / meshWidth n k ≤
        -deriv S y := by
    intro r hr y hy
    let i := (refinedIndex n k).symm r
    have hi : y ∈ meshCell 0 ((n+1)*k) i.val := by
      rw [cell_refine]
      exact hy
    simpa only [hw,mesh_refine,refinedWeights,Function.comp_apply,i,Equiv.apply_symm_apply]
      using hs i y hi (hr hy)
  simpa only [add_zero] using middleInterp_entropy hk hc hb u hm hcell 0 x

theorem ReverseEndpoint.refined_slope {f : Profile} (he : ReverseEndpoint γ C b w f)
    (hk : 0 < k) (hc : 0 < c) (hb : 0 < b)
    (hw : w.val = refinedWeights k c b (meanJumps u)) :
    ∃ q v : ℝ, ∃ S : ℝ → ℝ, ContDiff ℝ ∞ S ∧ Antitone S ∧
      (∀ x ≤ -1/4, S x = S (-1/4)) ∧ (∀ x ≥ 5/4, S x = S (5/4)) ∧
      eVariationOn S univ ≤ ENNReal.ofReal (C*b^6) ∧
      (∀ i : Fin (10*((n+1)*k)), ∀ x ∈ meshCell 0 ((n+1)*k) i.val, x ∈ Ioo 0 1 →
        w.val i / meshWidth 0 ((n+1)*k) ≤ -deriv S x) ∧
      (∀ x, ‖deriv (middleInterp u) x‖ ≤ -2*c*b*deriv S x) ∧
      SliceEq 1 f (fun x => gasState γ q v (S x)) := by
  obtain ⟨q,v,S,hS,hm,hl,hr,hv,hs,hf⟩ := he
  exact ⟨q,v,S,hS,hm,hl,hr,hv,hs,refined_interp_slope hk hc hb hw hm hs,hf⟩

end Glass
