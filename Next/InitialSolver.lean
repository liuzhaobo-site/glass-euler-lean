import Next.PairNorm
import Next.FanStar
import Next.FirstRiemann

open Set Real Filter MeasureTheory
open scoped Topology ENNReal
namespace Glass

theorem initial_solver {γ : ℝ} {p : State} (hg : 1 < γ) (hp : Physical γ p) :
    ∃ ε B D R : ℝ, 0 < ε ∧ 0 < B ∧ 0 < D ∧ 0 < R ∧
    ∀ f : Profile, Near 1 p ε f →
    let u₀ := soundPair γ ∘ f
    let uₚ := soundPair γ p
    let A := initialSize uₚ u₀
    let ρ := initialSize p f
    ENNReal.ofReal ρ = eLpNorm (fun x => f x-p) ∞ (dx 1) + tv 1 f ∧
    ENNReal.ofReal A = eLpNorm (fun x => p2 γ (f x)-p2 γ p) ∞ (dx 1) +
      tv2 1 (fun x => p2 γ (f x)-p2 γ p) ∧
    ∃ g : Profile, SliceEq 1 f g ∧
    Tendsto (fun n => l1 1 (stepTail g p n) f) atTop (𝓝 0) ∧
    ∀ n : ℕ, (Set.range (stepTail g p n)).Finite ∧ (∀ x ∉ Ioo 0 1, stepTail g p n x = p) ∧
      (∀ x ∈ Ioo 0 1, stepTail g p n x = sampleGas γ p g n (⌊x*((n:ℝ)+1)⌋₊+1)) ∧
      sampleGas γ p g n 0 = p ∧ sampleGas γ p g n (n+2) = p ∧
      (∀ x, Physical γ (stepTail g p n x) ∧ ‖stepTail g p n x-p‖ ≤ ρ) ∧
      eVariationOn (stepTail g p n) univ ≤ ENNReal.ofReal (4*ρ) ∧
      (∀ x, ‖soundPair γ (stepTail g p n x) - soundPair γ p‖ ≤ 4*A) ∧
      eVariationOn (soundPair γ ∘ stepTail g p n) univ ≤ ENNReal.ofReal (12*A) ∧
      let u := sampleRow (fun x => log (pressure γ (g x))) (log (pressure γ p)) n
      let w := sampleRow (fun x => g x 1) (p 1) n
      let s := sampleRow (fun x => entropy γ (g x)) (entropy γ p) n
      ∃ Q : ℕ → ℝ,
        (∀ i < n+2,
          starContact γ (u i) (w i) (s i) (u (i+1)) (w (i+1)) (s (i+1)) (Q i) ∧
          fanEnd γ (u i,w i,s i) (u i-Q i,starJump γ (u i) (s i) (u (i+1))
            (s (i+1)) (Q i),u (i+1)-Q i) = (u (i+1),w (i+1),s (i+1)) ∧
          |Q i-u i| ≤ R ∧
          (u i = u (i+1) → w i = w (i+1) → Q i = u i ∧
            starJump γ (u i) (s i) (u (i+1)) (s (i+1)) (Q i) = s (i+1)-s i)) ∧
        (∑ i ∈ Finset.range (n+2), (|Q i-u i|+|Q i-u (i+1)|)) ≤ D*A ∧
        (∑ i ∈ Finset.range (n+2), (|Q i-u i|+|Q i-u (i+1)|+
          |starJump γ (u i) (s i) (u (i+1)) (s (i+1)) (Q i)|)) ≤ B*ρ := by
  obtain ⟨ε,B,D,R,hε,hB,hD,hR,H⟩ := first_riemann hg hp
  refine ⟨ε,B,D,R,hε,hB,hD,hR,?_⟩
  intro f hf u₀ uₚ A ρ
  obtain ⟨hv,ha,g,he,ht,h⟩ := H f hf
  refine ⟨hv,ha.trans (pair_norm γ f p).symm,g,he,ht,?_⟩
  intro n
  obtain ⟨hl,hx,hz,hr,hb,hvar,hu,hs,Q,hQ,hA,hV⟩ := h n
  refine ⟨stepTail_finite g p n,hl,hx,hz,hr,hb,hvar,hu,hs,Q,?_,hA,hV⟩
  intro i hi
  exact ⟨(hQ i hi).1,fanEnd_star hg (hQ i hi).1,(hQ i hi).2⟩

end Glass

