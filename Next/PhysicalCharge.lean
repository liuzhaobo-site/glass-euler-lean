import Next.GammaLoss
import Next.RawTrace
import Next.OutgoingEntropy

open Set Real MeasureTheory
open scoped NNReal
noncomputable section
namespace Glass.ForwardGrid
variable {γ : ℝ} {n : ℕ} {c b : ℝ} {G : ForwardGrid n c b}

def Input.post (hg : 1 < γ) (a : G.Input) (x : ℝ) :=
  transmittedState hg b (middleInterp (G.u a.x) x) (a.S x-a.z)

def Input.pre (hg : 1 < γ) (a : G.Input) (x : ℝ) :=
  incidentState hg b (middleInterp (G.u a.x) x) (a.S x-a.z)

def Input.charged (hg : 1 < γ) (a : G.Input) (W : Profile) (E : ℝ → ℝ) :=
  IntegrableOn E (Ioo 0 1) ∧ ∀ x ∈ Ioo (0:ℝ) 1,
    dist (W x) (a.pre hg x) ≤ E x ∧
    (∀ i, |gammaFlux γ b (W x) i - gammaFlux γ b (a.post hg x) i| ≤ E x) ∧
    max (entropy γ (W x) - entropy γ (a.post hg x)) 0 ≤ E x

theorem charge_estimate (hg : 1 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ≥0, ∀ {b A B : ℝ}
      {f : ℝ → ℝ × ℝ} {S : ℝ → ℝ},
    0 < b → b ≤ 1/4 → BoundedVariationOn f (Ioo 0 1) → BoundedVariationOn S (Ioo 0 1) →
    (∀ x ∈ Ioo (0:ℝ) 1, ‖f x‖ ≤ A) →
    (∀ x ∈ Ioo (0:ℝ) 1, |S x - entropy γ (reference γ)| ≤ B) →
    (1-alpha γ)*A + beta γ*B ≤ b/8 →
    ∃ g : ℝ → ℝ, BoundedVariationOn g (Ioo 0 1) ∧
      (∀ x ∈ Ioo (0:ℝ) 1,
        incidentState hg b (f x) (g x) = gasState γ (f x).1 (f x).2 (S x) ∧
        fixedStrength hg b (f x).1 (g x) ∈ Icc (b/2) (3*b/2)) ∧
      ∀ {n j : ℕ} {c R C D : ℝ} {G : ForwardGrid n c b} {a : G.Input},
      G.Ready R a → G.Estimates γ C D j → 0 < n → 0 ≤ R → 0 ≤ C → 0 < c →
      G.u a.x = midSamples n f → G.out a.x = midSamples n g →
      A+C*c^5*b^7 ≤ δ*b → 2*(R*b^6)+(B+gainBound γ b A B) ≤ δ*b →
      let V := (eVariationOn f (Ioo 0 1)).toReal
      let W := (eVariationOn S (Ioo 0 1)).toReal
      ∃ E : ℝ → ℝ, a.charged hg (fun x => gasState γ (f x).1 (f x).2 (S x)) E ∧
        (∫ x in Ioo (0:ℝ) 1, E x) ≤
          K * (2*V + (W + gainBound γ b V W) + R*b^6) / (n+1:ℝ) := by
  obtain ⟨δ,hδ,K,hK⟩ := raw_control hg
  refine ⟨δ,hδ,K,?_⟩
  intro b A B f S hb hb' hf hs h₁ h₂ h
  obtain ⟨g,hg',hvar,hg₀⟩ := outgoing_entropy hg hb hb' hf hs h₁ h₂ h
  refine ⟨g,hg',fun x hx => ⟨(hg₀ x hx).1,(hg₀ x hx).2.2⟩,?_⟩
  intro n j c R C D G a ha he hn hr hC hc hu ho h₃ h₄ V W
  obtain ⟨E,hE,he₀,hcost⟩ := hK ha he hn hr hC hc hb hb' hf hg' hu ho h₁
    (fun x hx => (hg₀ x hx).2.1) h₃ h₄
  refine ⟨E,⟨hE,?_⟩,hcost.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hvar) le_rfl)
      K.coe_nonneg) (by positivity))⟩
  intro x hx
  have hpay := gamma_loss hg hb (he₀ x hx)
  dsimp only at hpay
  rw [(hg₀ x hx).1] at hpay
  exact hpay

end Glass.ForwardGrid
