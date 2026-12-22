import Next.ReadyBounds

open Set Real
open scoped ContDiff
namespace Glass.ForwardGrid

variable {γ : ℝ}

/-- Only the first half-cell values and the two global variation
budgets are needed for smallness at every point of the line. -/
theorem ready_trace (hg : 1 < γ) :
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
    ∀ x, acousticC γ (Q x) (S x) * chi γ (q x - Q x) = chi γ b ∧
      fixedStrength hg b (q x) (S x) ∈ Icc (b/2) (2*b) ∧
      exp (Q x)*(beta γ/2*(-deriv a.S x)) ≤ -deriv P x ∧
      -deriv P x ≤ exp (Q x)*(2*(-deriv a.S x)) ∧
      |deriv P x| / acousticC γ (Q x) (S x) ≤ deriv V x := by
  obtain ⟨δ,hδ,hnear⟩ := strength_near hg
  refine ⟨δ,hδ,?_⟩
  intro n j c b C D R G a ha he hn hr hb hb' hc hu hs q v S Q P V
  have hq : ContDiff ℝ ∞ q := (middleInterp_smooth _).fst
  have hv : ContDiff ℝ ∞ v := (middleInterp_smooth _).snd
  have hS : ContDiff ℝ ∞ S := ha.2.1.sub contDiff_const
  have hQ : ContDiff ℝ ∞ Q :=
    hq.add ((fixedStrength_smooth hg b).comp (hq.prodMk hS))
  have hV : ContDiff ℝ ∞ V :=
    hv.sub ((hQ.exp.sub hq.exp).div_const _)
  refine ⟨hQ,hV,fun x => ?_⟩
  obtain ⟨h₁,h₂⟩ := ha.bounds he hn hr x
  obtain ⟨hp,hd⟩ := hnear hb hb' (h₁.trans hu) (h₂.trans hs)
  exact ⟨(fixedLogP_iff hg b (q x) (S x) (Q x)).mpr rfl,hd,
    ha.sign hg hb hb' hc x hp hd⟩

end Glass.ForwardGrid
