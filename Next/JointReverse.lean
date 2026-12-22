import Next.CoupledFixed
import Next.ReverseSlope
import Next.StarVariation

/-! Terminal entropy matching from the forward estimates. -/
noncomputable section
open Set Real
open scoped ContDiff
namespace Glass

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ}

def ForwardErrors {n : ℕ} {K : Set V} (γ b c C D : ℝ) (j : ℕ)
    (out : trialDomain n (√c*b) K → CellMeans n)
    (move : trialDomain n (√c*b) K → K) : Prop :=
  ∀ x, move x = (⟨x.val.2,x.property.2⟩ : K) →
    ∃ (pulses : Fin j → Strengths n) (W : ℝ), W ≤ D*j*b^3 ∧
      (∀ i, ‖pulses i - deriv (jump γ) b • x.val.1‖ ≤ C*c*b^3) ∧
      ‖adjacent (out x) - ∑ i, pulses i‖ ≤ C*(c*j*b^3 + b^2*W)

theorem joint_reverse_match (hg : 1 < γ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
      {n k j : ℕ} {K : Set V} {b c C D R H : ℝ}
      {d : ReverseData ((n+1)*k) c b},
      IsCompact K → Convex ℝ K → K.Nonempty → 0 < n → 0 < k → 0 < j →
      0 < b → b ≤ c → c ≤ 1/2 → 0 ≤ R → R ≤ C → 0 ≤ D →
      C*(3+D)*√c < shockCoeff γ / 4 →
      0 ≤ H → R*b ≤ ρ → ReverseConditions γ R H d →
      ∀ (u : trialDomain n (√c*b) K → Fin (n+1) → E)
        (out : trialDomain n (√c*b) K → CellMeans n)
        (move : trialDomain n (√c*b) K → K),
        Continuous u → Continuous out → Continuous move →
        (∀ x, BaseWeights n k c b (meshWeights k c b (meanJumps (u x)))) →
        ForwardErrors γ b c C D j out move →
      ∃ (x : trialDomain n (√c*b) K) (w : Weights ((n+1)*k) c b) (y : d.domain),
        move x = (⟨x.val.2,x.property.2⟩ : K) ∧
        w.val = refinedWeights k c b (meanJumps (u x)) ∧ d.update (w,y) = y ∧
        ∃ (q v : ℝ) (S : ℝ → ℝ), ContDiff ℝ ∞ S ∧ Antitone S ∧
          (∀ x ≤ -1/4, S x = S (-1/4)) ∧ (∀ x ≥ 5/4, S x = S (5/4)) ∧
          eVariationOn S univ ≤ ENNReal.ofReal (R*b^6) ∧
          (∀ z, ‖deriv (middleInterp (u x)) z‖ ≤ -2*c*b*deriv S z) ∧
          SliceEq 1 (d.path (w,y) H) (fun z => gasState γ q v (S z)) ∧
          adjacent (midSamples n S) = adjacent (out x) ∧
          ∃ z : ℝ, ∀ i, midSamples n S i = out x i + z := by
  obtain ⟨ρ,hρ,hs⟩ := reverse_sampler hg
  refine ⟨ρ,hρ,?_⟩
  intro V E _ _ _ _ _ n k j K b c C D R H d hK hv hne hn hk hj hb hbc hc hR hC hD hcut hH hρ' hd
    u out move hu ho hm hw he
  have hc' := hb.trans_le hbc
  let w : trialDomain n (√c*b) K → Weights ((n+1)*k) c b :=
    fun x => ⟨refinedWeights k c b (meanJumps (u x)),refinedWeights_base (hw x)⟩
  have hW : Continuous w := ((refinedWeights_continuous n k c b).comp hu).subtype_mk _
  obtain ⟨star,hstar,hg'⟩ := hs hH hn hρ' hd
  obtain ⟨x,y,hx,hy,hp⟩ := coupled_fixed hK hv hne (mul_pos (sqrt_pos.mpr hc') hb)
    hd w hW star hstar out ho move hm j
  obtain ⟨q,v,S,hS,ha,hl,hr,ht,_,hder,hz⟩ :=
    ((hd.2.2.2.2.2 (w x) y hy).2.2.2).refined_slope (u := u x) hk hc' hb rfl
  refine ⟨x,w x,y,hx,rfl,hy,q,v,S,hS,ha,hl,hr,ht,hder,hz,?_⟩
  rw [hg' _ _ hy q v S hz] at hp
  obtain ⟨p,W,hW',hpu,hres⟩ := he x hx
  have ht' := star_residual hres (star_variation hn (by positivity) ht)
  refine match_of_errors hg hj hb hbc hc (hR.trans hC) hD hcut hW' hpu (ht'.trans ?_) hp
  linarith only [mul_le_mul_of_nonneg_right hC (show 0 ≤ b^6 by positivity)]

end Glass
