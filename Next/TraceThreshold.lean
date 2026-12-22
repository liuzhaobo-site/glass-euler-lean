import Next.TraceRectangle

open Real Set
namespace Glass.ForwardGrid

variable {γ b c C D R δ : ℝ} {n j : ℕ} {G : ForwardGrid n c b} {a : G.Input}

theorem Ready.param_bound (h : G.Ready R a) (he : G.Estimates γ C D j)
    (hg : 1 < γ) (hn : 0 < n) (hr : 0 ≤ R) (hb : 0 < b) (hb' : b ≤ 1)
    (hδ : 0 < δ) (hu : ‖G.u a.x 0‖ + C*c^5*b^7 ≤ δ*b)
    (hs : 2*(R*b^6) + |G.out a.x 0 - (entropy γ (reference γ) + jump γ b)| ≤ δ*b)
    (x : ℝ) : ‖a.param x‖ ≤ 1+δ+|entropy γ (reference γ)|+jump γ 1 := by
  have ht := (he.trace_bound a x).trans hu
  have hv := (h.bounds he hn hr x).2.trans hs
  have h₁ := jump_pos hg hb
  have h₂ := (jump_strictMono hg).monotone hb'
  have h₃ := abs_nonneg (entropy γ (reference γ))
  have h₄ := mul_le_of_le_one_right hδ.le hb'
  rw [Input.param,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hb,max_le_iff,max_le_iff]
  refine ⟨by linarith,by linarith,?_⟩
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hv,le_abs_self (entropy γ (reference γ)),
    neg_le_abs (entropy γ (reference γ))]

theorem rectangle_small (hg : 1 < γ) {L m : ℝ} (hL : 0 < L) (hm : 0 < m) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/4 ∧ ∀ b : ℝ, 0 < b → b ≤ η →
      m/2+L*b^6 ≤ m ∧ 2*(L*b^6)/(alpha γ*(m/2)) ≤ b/32 := by
  have ha := (alpha_bounds hg).1
  refine ⟨min (1/4) (min ((m/2)/L) ((alpha γ*m/128)/L)),by positivity,
    min_le_left _ _,?_⟩
  intro b hb h
  obtain ⟨h₀,h₁,h₂⟩ := show b ≤ 1/4 ∧ b ≤ m/2/L ∧ b ≤ alpha γ*m/128/L by
    simpa only [le_min_iff] using h
  have h₃ : b ≤ 1 := by linarith
  have hp : b^5 ≤ b := pow_le_of_le_one hb.le h₃ (by decide)
  have h₄ : b^6 ≤ b := pow_le_of_le_one hb.le h₃ (by decide)
  constructor
  · linarith only [(le_div_iff₀ hL).mp h₁,mul_le_mul_of_nonneg_left h₄ hL.le]
  · apply (div_le_iff₀ (by positivity : 0 < alpha γ*(m/2))).mpr
    have hh := (mul_le_mul_of_nonneg_left hp hL.le).trans ((le_div_iff₀' hL).mp h₂)
    linarith only [mul_le_mul_of_nonneg_right hh hb.le]

end Glass.ForwardGrid
