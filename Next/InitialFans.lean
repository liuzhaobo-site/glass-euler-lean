import Next.StepSample
import Next.InitialCoordinates

open Set Real Filter MeasureTheory
open scoped Topology
namespace Glass

theorem initial_fans {γ : ℝ} {p : State} (hg : 1 < γ) (hp : Physical γ p) :
    ∃ ε B R : ℝ, 0 < ε ∧ 0 < B ∧ 0 < R ∧
    ∀ {ρ : ℝ} {f : Profile}, 0 < ρ → ρ ≤ ε → Near 1 p ρ f →
    ∃ g : Profile, SliceEq 1 f g ∧
    Tendsto (fun n => l1 1 (stepTail g p n) f) atTop (𝓝 0) ∧
    ∀ n : ℕ, (∀ x ∉ Ioo 0 1, stepTail g p n x = p) ∧
      (∀ x ∈ Ioo 0 1, stepTail g p n x = sampleGas γ p g n (⌊x*((n:ℝ)+1)⌋₊+1)) ∧
      sampleGas γ p g n 0 = p ∧ sampleGas γ p g n (n+2) = p ∧
      (∀ x, Physical γ (stepTail g p n x) ∧ ‖stepTail g p n x-p‖ ≤ ρ) ∧
      eVariationOn (stepTail g p n) univ ≤ ENNReal.ofReal (4*ρ) ∧
      let u := sampleRow (fun x => log (pressure γ (g x))) (log (pressure γ p)) n
      let w := sampleRow (fun x => g x 1) (p 1) n
      let s := sampleRow (fun x => entropy γ (g x)) (entropy γ p) n
      ∃ Q : ℕ → ℝ,
        (∀ i < n+2,
          starContact γ (u i) (w i) (s i) (u (i+1)) (w (i+1)) (s (i+1)) (Q i) ∧
          |Q i-u i| ≤ R ∧
          (u i = u (i+1) → w i = w (i+1) → Q i = u i ∧
            starJump γ (u i) (s i) (u (i+1)) (s (i+1)) (Q i) = s (i+1)-s i)) ∧
        (∑ i ∈ Finset.range (n+2), (|Q i-u i|+|Q i-u (i+1)|)) ≤ B*ρ ∧
        (∑ i ∈ Finset.range (n+2), (|Q i-u i|+|Q i-u (i+1)|+
          |starJump γ (u i) (s i) (u (i+1)) (s (i+1)) (Q i)|)) ≤ B*ρ := by
  obtain ⟨η,K,hη,hK,H⟩ := initial_coordinates hg hp
  obtain ⟨δ,C,R,hδ,hC,hR,hs⟩ := sampled_riemann hg (log (pressure γ p)) (p 1) (entropy γ p)
  refine ⟨min η (min δ 1/K),C*K,R,lt_min hη (by positivity),by positivity,hR,?_⟩

  intro ρ f hρ hε hf
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hε
  have h₃ := le_min_iff.mp ((le_div_iff₀' hK).mp h₂)
  obtain ⟨g,he,hp',hv,hq,hw,hS⟩ := H hρ h₁ hf
  obtain ⟨ht,hstep⟩ := step_sample hg hp hρ he hp' hv
  refine ⟨g,he,ht,?_⟩
  intro n
  obtain ⟨hl,hx,hz,hr,hb,hvar⟩ := hstep n
  refine ⟨hl,hx,hz,hr,hb,hvar,?_⟩
  have hstrength := hs (K*ρ) (K*ρ) (mul_pos hK hρ).le h₃.1 le_rfl h₃.2 _ _ _ hq hw hS n
  simpa only [mul_assoc C K ρ] using hstrength

end Glass

