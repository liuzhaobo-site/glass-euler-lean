import Next.PairSign
import Next.WideStrip
import Next.BehindSpatial
import Next.TiltEuler

open Set Real
namespace Glass.ForwardGrid
variable {γ : ℝ}

set_option maxHeartbeats 350000 in
theorem propagation_from_data (hg : 1 < γ) {C R : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ R) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∀ {n j : ℕ} {b c D : ℝ}
      {G : ForwardGrid n c b} {a : G.Input},
    G.Ready R a → G.Estimates γ C D j → 0 < n → 0 < c → c ≤ 1 → 2*c ≤ beta γ/160 → 0 < b → b ≤ η →
    ‖G.u a.x 0‖ + C*c^5*b^7 ≤ δ*b →
    2 * (R*b^6) + |G.out a.x 0 - (entropy γ (reference γ) + jump γ b)| ≤ δ*b →
    let d := 1/chi γ b
    let r := (1-b/64)/chi γ b
    ∀ {q v : Tilt.Plane → ℝ},
    (∀ x, (q (4+d*(1-x),x),v (4+d*(1-x),x)) = outgoingPair hg (a.param x)) →
    (∀ p ∈ Tilt.strip 1 1 4 12 d r, Tilt.SmoothAt γ q v (fun x => a.S x-a.z) p) →
    Behind hg a q v d r ∧
    (∃ Q V : ℝ, SliceEq 1 (a.behind γ q v 8)
      (fun x => gasState γ Q V (a.S x-a.z))) ∧
    (∀ p ∈ Tilt.strip 1 1 4 12 d r,
      deriv (fun u => a.behind γ q v u p.1) p.2 +
        deriv (fun y => flux γ (a.behind γ q v p.2 y)) p.1 = 0) ∧
    ∀ {l k u : ℝ}, l ≤ k → k ≤ 1 → 4+d*(1-l) ≤ u → u ≤ 8 →
      let P := fun x => exp (q (u,x))
      MonotoneOn P (Icc l k) ∧
      eVariationOn (fun x => v (u,x)) (Icc l k) ≤ ENNReal.ofReal (P k-P l) ∧
      eVariationOn P (Icc l k) ≤ ENNReal.ofReal (P k-P l) := by
  obtain ⟨δ,η,hδ,hη,hbe⟩ := behind_from_data hg hC hr
  obtain ⟨δ',hδ',htr⟩ := pair_sign hg
  refine ⟨min δ δ',min η (1/4),lt_min hδ hδ',lt_min hη (by norm_num),?_⟩
  intro n j b c D G a h he hn hc hc' hc₀ hb hb' hu hs d r q v ht hsol
  obtain ⟨hη',hb₁⟩ := le_min_iff.mp hb'
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left δ δ') hb.le
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right δ δ') hb.le
  obtain ⟨hr',hrd,hbck⟩ := hbe h he hn hc hc' hb hη' (hu.trans h₁) (hs.trans h₁) ht hsol
  have hd : d ≤ 1 := inv_chi_le hg hb
  refine ⟨hbck,hbck.terminal_slice h hr' hrd hd,
    ?_,?_⟩
  · intro p hp
    simpa only [Input.behind] using Tilt.AcousticAt.euler hg (hsol p hp).1
  have hh := htr h he hn hr hb hb₁ hc₀ (hu.trans h₂) (hs.trans h₂)
  intro l k u hl hk hw hw'
  exact hbck.variation h hr' hrd hd hh hl hk hw hw'

end Glass.ForwardGrid
