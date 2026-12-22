import Next.StepSample
import Next.SoundStep
import Next.JointInitial

open Set Real Filter MeasureTheory
open scoped Topology
namespace Glass

theorem joint_fans {γ : ℝ} {p : State} (hg : 1 < γ) (hp : Physical γ p) :
    ∃ ε B D R : ℝ, 0 < ε ∧ 0 < B ∧ 0 < D ∧ 0 < R ∧
    ∀ {ρ A : ℝ} {f : Profile}, 0 ≤ ρ → ρ ≤ ε → 0 ≤ A → Near 1 p ρ f →
      Near 1 (soundPair γ p) A (soundPair γ ∘ f) →
    ∃ g : Profile, SliceEq 1 f g ∧
    Tendsto (fun n => l1 1 (stepTail g p n) f) atTop (𝓝 0) ∧
    ∀ n : ℕ, (∀ x ∉ Ioo 0 1, stepTail g p n x = p) ∧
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
          |Q i-u i| ≤ R ∧
          (u i = u (i+1) → w i = w (i+1) → Q i = u i ∧
            starJump γ (u i) (s i) (u (i+1)) (s (i+1)) (Q i) = s (i+1)-s i)) ∧
        (∑ i ∈ Finset.range (n+2), (|Q i-u i|+|Q i-u (i+1)|)) ≤ D*A ∧
        (∑ i ∈ Finset.range (n+2), (|Q i-u i|+|Q i-u (i+1)|+
          |starJump γ (u i) (s i) (u (i+1)) (s (i+1)) (Q i)|)) ≤ B*ρ := by
  obtain ⟨η,K,hη,hK,H⟩ := joint_initial hg hp
  obtain ⟨δ,C,R,hδ,hC,hR,hs⟩ := sampled_riemann hg (log (pressure γ p)) (p 1) (entropy γ p)
  refine ⟨min η (min δ 1/K),C*K,C*2,R,lt_min hη (by positivity),by positivity,by positivity,hR,?_⟩

  intro ρ A f hρ hε ha hf hpair
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hε
  have h₃ := le_min_iff.mp ((le_div_iff₀' hK).mp h₂)
  obtain ⟨g,he,hp',hv,hq,hw,hS⟩ := H hρ h₁ ha hf hpair
  obtain ⟨ht,hstep⟩ := step_sample hg hp (show 0 < ρ+1 by positivity) he
    (fun x => ⟨(hp' x).1,(hp' x).2.trans (by linarith)⟩)
    (hv.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  refine ⟨g,he,ht,?_⟩
  intro n
  obtain ⟨hl,hx,hz,hr,hb,_⟩ := hstep n
  obtain ⟨hamp,hvar⟩ := stepTail_budget hρ (by positivity)
    (f := g) (p := p) (fun x _ => (hp' x).2) hv n
  obtain ⟨hamp',hvar'⟩ := sound_step (by positivity) hq hw n
  have hmin := min_le_left (2*A) (K*ρ)
  refine ⟨hl,hx,hz,hr,fun x => ⟨(hb x).1,hamp x⟩,
    hvar.trans (ENNReal.ofReal_le_ofReal (by linarith)),
    fun x => (hamp' x).trans (by linarith only [hmin]),
    hvar'.trans (ENNReal.ofReal_le_ofReal (by linarith only [hmin])),?_⟩
  obtain ⟨Q,hQ,hA,hV⟩ := hs (min (2*A) (K*ρ)) (K*ρ) (by positivity)
    ((min_le_right _ _).trans h₃.1) (min_le_right _ _) h₃.2 _ _ _ hq hw hS n
  rw [mul_assoc C K ρ,mul_assoc C 2 A]
  exact ⟨Q,hQ,hA.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le),
    hV⟩

end Glass

