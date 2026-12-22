import Next.CellStrength

open Set Real
open scoped ContDiff
namespace Glass.ForwardGrid

variable {γ : ℝ}

theorem trace_sign_estimate (hg : 1 < γ) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {n j : ℕ} {c b C D R : ℝ} {G : ForwardGrid n c b} {a : G.Input},
    G.Ready R a → G.Estimates γ C D j →
    0 < n → 0 ≤ R → 0 < b → b ≤ 1/4 → 2*c ≤ beta γ/160 →
    ‖G.u a.x 0‖ + C*c^5*b^7 ≤ δ*b →
    2 * (R*b^6) + |G.out a.x 0 - (entropy γ (reference γ) + jump γ b)| ≤ δ*b →
    let q := fun t => (middleInterp (G.u a.x) t).1
    let v := fun t => (middleInterp (G.u a.x) t).2
    let S := fun t => a.S t - a.z
    let Q := fun y => fixedLogP hg b (q y) (S y)
    let P := fun y => exp (Q y)
    let V := fun y => fixedVelocity hg b (q y) (v y) (S y)
    ContDiff ℝ ∞ Q ∧ ContDiff ℝ ∞ V ∧
    ∀ x, ‖deriv (middleInterp (G.u a.x)) x‖ ≤ -2*c*b*deriv S x ∧
      HasDerivAt (fixedLogP hg b (q x))
        (beta γ/(1-alpha γ-deriv (fun z => log (chi γ z)) (q x-Q x))) (S x) ∧
      beta γ/(1-alpha γ) < deriv (fixedLogP hg b (q x)) (S x) ∧
      deriv (fixedLogP hg b (q x)) (S x) < 1 ∧
      exp (-1)*(beta γ/2)*(-deriv S x) ≤ -deriv P x ∧
      -deriv P x ≤ 2*exp 1*(-deriv S x) ∧
      |deriv P x| / acousticC γ (Q x) (S x) ≤ deriv V x := by
  obtain ⟨δ,hδ,ht⟩ := ready_trace hg
  refine ⟨min δ 1,lt_min hδ one_pos,?_⟩
  intro n j c b C D R G a ha he hn hr hb hb' hc hu hs q v S Q P V
  have hle := mul_le_mul_of_nonneg_right (min_le_left δ 1) hb.le
  obtain ⟨hQ,hV,hx⟩ := ht ha he hn hr hb hb' hc (hu.trans hle) (hs.trans hle)
  refine ⟨hQ,hV,?_⟩
  intro x
  obtain ⟨_,hd,hl,hh,hv⟩ := hx x
  have hq : |q x| ≤ b := ((ha.bounds he hn hr x).1.trans hu).trans
    (mul_le_of_le_one_left hb.le (min_le_right _ _))
  have hQ' : Q x ∈ Icc (-1:ℝ) 1 := by
    change fixedStrength hg b (q x) (S x) ∈ Icc (b/2) (2*b) at hd
    unfold Q fixedLogP
    constructor <;> linarith only [(abs_le.mp hq).1,(abs_le.mp hq).2,hd.1,hd.2,hb,hb']
  have hsx : deriv S x = deriv a.S x :=
    (((ha.2.1.differentiable (by simp)) x).hasDerivAt.sub_const a.z).deriv
  have hnS : 0 ≤ -deriv a.S x := neg_nonneg.mpr ha.2.2.1.deriv_nonpos
  obtain ⟨h₁,h₂⟩ := fixedLogP_bounds hg b (q x) (S x)
  rw [hsx]
  refine ⟨ha.2.2.2.2.2.2.1 x,fixedLogP_deriv hg _ _ _,h₁,h₂,?_,?_,hv⟩
  · rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hQ'.1)
      (mul_nonneg (half_pos (beta_pos hg)).le hnS)) hl
  · rw [mul_comm 2 (exp 1),mul_assoc]
    exact le_trans hh (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hQ'.2) (by positivity))

end Glass.ForwardGrid
