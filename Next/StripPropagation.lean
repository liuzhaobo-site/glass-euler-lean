import Next.TiltContinue
import Next.Propagation

open Set Real
namespace Glass.ForwardGrid
variable {γ : ℝ}

set_option maxHeartbeats 350000 in
theorem strip_propagation (hg : 1 < γ) {C R : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ R) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∀ {n j : ℕ} {b c D : ℝ}
      {G : ForwardGrid n c b} {a : G.Input},
    G.Ready R a → G.Estimates γ C D j → 0 < n → 0 < c → c ≤ 1 → 2*c ≤ beta γ/160 → 0 < b → b ≤ η →
    ‖G.u a.x 0‖ + C*c^5*b^7 ≤ δ*b →
    2 * (R*b^6) + |G.out a.x 0 - (entropy γ (reference γ) + jump γ b)| ≤ δ*b →
    let d := 1/chi γ b
    let r := (1-b/64)/chi γ b
    ∃ q v : Tilt.Plane → ℝ,
    (∀ x, (q (4+d*(1-x),x),v (4+d*(1-x),x)) = outgoingPair hg (a.param x)) ∧
    (∀ p ∈ Tilt.strip 1 1 4 12 d r, Tilt.SmoothAt γ q v (fun x => a.S x-a.z) p) ∧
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
  obtain ⟨δ,η,hδ,hη,H⟩ := strip_solution tilt_restart hg hC hr
  obtain ⟨δ',η',hδ',hη',H'⟩ := propagation_from_data hg hC hr
  refine ⟨min δ δ',min η η',lt_min hδ hδ',lt_min hη hη',?_⟩
  intro n j b c D G a h he hn hc hc' hc₀ hb hb' hu hs d r
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb'
  have ha := mul_le_mul_of_nonneg_right (min_le_left δ δ') hb.le
  have ha' := mul_le_mul_of_nonneg_right (min_le_right δ δ') hb.le
  obtain ⟨q,v,ht,hv⟩ := H h he hn hc hc' hc₀ hb h₁ (hu.trans ha) (hs.trans ha)
  exact ⟨q,v,ht,hv,H' h he hn hc hc' hc₀ hb h₂ (hu.trans ha') (hs.trans ha') ht hv⟩

end Glass.ForwardGrid

