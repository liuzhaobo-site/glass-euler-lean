import Next.TraceSignEstimate

open Set Real
namespace Glass.ForwardGrid
variable {γ : ℝ}

theorem pair_sign (hg : 1 < γ) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {n j : ℕ} {c b C D R : ℝ} {G : ForwardGrid n c b} {a : G.Input},
    G.Ready R a → G.Estimates γ C D j →
    0 < n → 0 ≤ R → 0 < b → b ≤ 1/4 → 2*c ≤ beta γ/160 →
    ‖G.u a.x 0‖ + C*c^5*b^7 ≤ δ*b →
    2 * (R*b^6) + |G.out a.x 0 - (entropy γ (reference γ) + jump γ b)| ≤ δ*b →
    ∀ x, |deriv (fun y => exp (outgoingPair hg (a.param y)).1) x| /
      acousticC γ (outgoingPair hg (a.param x)).1 (a.S x - a.z) ≤
      deriv (fun y => (outgoingPair hg (a.param y)).2) x := by
  obtain ⟨δ,hδ,htr⟩ := trace_sign_estimate hg
  refine ⟨δ,hδ,?_⟩
  intro n j c b C D R G a ha he hn hr hb hb' hc hu hs x
  obtain ⟨_,_,ht⟩ := htr ha he hn hr hb hb' hc hu hs
  simpa only [outgoingPair,Input.param] using (ht x).2.2.2.2.2.2

end Glass.ForwardGrid
