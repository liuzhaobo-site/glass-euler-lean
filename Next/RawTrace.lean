import Next.CellStrength
import Next.ShockMajorant

open Real Set MeasureTheory
open scoped NNReal
namespace Glass.ForwardGrid

variable {γ : ℝ}

theorem raw_control (hg : 1 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ≥0,
    ∀ {n j : ℕ} {c b R C D A B : ℝ} {G : ForwardGrid n c b} {a : G.Input}
      {f : ℝ → ℝ × ℝ} {g : ℝ → ℝ},
      G.Ready R a → G.Estimates γ C D j → 0 < n → 0 ≤ R → 0 ≤ C → 0 < c →
      0 < b → b ≤ 1/4 →
      BoundedVariationOn f (Ioo 0 1) → BoundedVariationOn g (Ioo 0 1) →
      G.u a.x = midSamples n f → G.out a.x = midSamples n g →
      (∀ x ∈ Ioo (0:ℝ) 1, ‖f x‖ ≤ A) →
      (∀ x ∈ Ioo (0:ℝ) 1, |g x - (entropy γ (reference γ) + jump γ b)| ≤ B) →
      A + C*c^5*b^7 ≤ δ*b → 2*(R*b^6)+B ≤ δ*b →
      ∃ E : ℝ → ℝ, IntegrableOn E (Ioo 0 1) ∧
        (∀ x ∈ Ioo (0:ℝ) 1,
          shockLoss hg b (f x) (middleInterp (G.u a.x) x) (g x) (a.S x-a.z) ≤ E x) ∧
        (∫ x in Ioo (0:ℝ) 1, E x) ≤ K *
          (2*(eVariationOn f (Ioo 0 1)).toReal + (eVariationOn g (Ioo 0 1)).toReal + R*b^6) /
          (n+1:ℝ) := by
  obtain ⟨δ,hδ,hnear⟩ := strength_near hg
  let M := 1+δ+|entropy γ (reference γ)|+jump γ 1
  obtain ⟨K,hK⟩ := shock_majorant hg M
  refine ⟨δ,hδ,K,?_⟩
  intro n j c b R C D A B G a f g h he hn hr hC hc hb hb' hf hg' hu ho h₁ h₂ h₃ h₄
  have hb₁ : b ≤ 1 := by linarith
  obtain ⟨h₅,h₆⟩ := first_cell_bounds hn hg' hu ho h₁ h₂
  have hu' := (add_le_add h₅ le_rfl).trans h₃
  have hs' := (add_le_add le_rfl h₆).trans h₄
  refine hK h hn hr hf hg' hu ho ?_ (fun x _ =>
    h.param_bound he hg hn hr hb hb₁ hδ hu' hs' x) ?_
  · intro x hx
    have hv : ‖f x‖ ≤ δ*b :=
      (h₁ x hx).trans ((le_add_of_nonneg_right (by positivity)).trans h₃)
    have hs : |g x - (entropy γ (reference γ) + jump γ b)| ≤ δ*b :=
      (h₂ x hx).trans ((le_add_of_nonneg_left (by positivity)).trans h₄)
    have h₇ := jump_pos hg hb
    have h₈ := (jump_strictMono hg).monotone hb₁
    have h₉ := abs_nonneg (entropy γ (reference γ))
    have h₁₀ := mul_le_of_le_one_right hδ.le hb₁
    unfold M
    rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hb,max_le_iff,max_le_iff]
    refine ⟨by linarith,by linarith,?_⟩
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hs,le_abs_self (entropy γ (reference γ)),
      neg_le_abs (entropy γ (reference γ))]
  · intro x _
    obtain ⟨hq,hs⟩ := h.bounds he hn hr x
    exact lt_of_lt_of_le (by positivity)
      (hnear hb hb' (hq.trans hu') (hs.trans hs')).2.1

end Glass.ForwardGrid
