import Next.BehindBV

open Set Real
namespace Glass.ForwardGrid
variable {γ : ℝ}

set_option maxHeartbeats 700000 in
theorem classical_bv (hg : 1 < γ) {C R : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ R) :
    ∃ δ η B : ℝ, 0 < δ ∧ 0 < η ∧ 0 < B ∧ ∀ {n j : ℕ} {b c D : ℝ}
      {G : ForwardGrid n c b} {a : G.Input},
    G.Ready R a → G.Estimates γ C D j → 0 < n → 0 < c → c ≤ 1 → 2*c ≤ beta γ/160 → 0 < b → b ≤ η →
    ‖G.u a.x 0‖ + C*c^5*b^7 ≤ δ*b →
    2 * (R*b^6) + |G.out a.x 0 - (entropy γ (reference γ) + jump γ b)| ≤ δ*b →
    let d := 1/chi γ b
    let r := (1-b/64)/chi γ b
    ∃ q v : Tilt.Plane → ℝ,
    (∀ x, (q (4+d*(1-x),x),v (4+d*(1-x),x)) = outgoingPair hg (a.param x)) ∧
    (∀ p ∈ Tilt.strip 1 1 4 12 d r, Tilt.SmoothAt γ q v (fun x => a.S x-a.z) p ∧
      ContDiffAt ℝ 1 v (p.2,p.1)) ∧
    Behind hg a q v d r ∧
    (∀ x ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (4+d*(1+1/4)+x+1/4) 8,
      (q (t,x),v (t,x)) = outgoingPair hg (a.param (-1/4))) ∧
    (let S := fun y => a.S y-a.z
     let W := fun i x t => deriv (fun y => Tilt.Z γ q v S i (x,y)) t
     ∃ m : ℝ, m ≤ 0 ∧
       (∃ i, ∃ x ≤ 1, 4-d*(x-1) ≤ 8-r*(x-1) ∧ W i x (4-d*(x-1)) = m) ∧
       ∀ p ∈ Tilt.strip 1 1 4 8 d r,
         Tilt.sound γ q S p * |deriv (fun y => v (p.2,y)) p.1| ≤
           deriv (fun y => exp (q (p.2,y))) p.1 ∧
         ∀ i, W i p.1 p.2 ∈ Icc m 0 ∧
           beta γ * deriv S p.1 + (1-alpha γ) * W i p.1 p.2 / exp (q (p.2,p.1)) ≤ 0) ∧
    (∃ Q V : ℝ, SliceEq 1 (a.behind γ q v 8)
      (fun x => gasState γ Q V (a.S x-a.z))) ∧
    (∀ p ∈ Tilt.strip 1 1 4 12 d r,
      deriv (fun u => a.behind γ q v u p.1) p.2 +
        deriv (fun y => flux γ (a.behind γ q v p.2 y)) p.1 = 0) ∧
    ∀ {l k u : ℝ}, l ≤ k → k ≤ 1 → 4+d*(1-l) ≤ u → u ≤ 8 →
      let P := fun x => exp (q (u,x))
      eVariationOn (a.behind γ q v u) (Icc l k) ≤ ENNReal.ofReal (B*b^6) ∧
      MonotoneOn P (Icc l k) ∧
      eVariationOn (fun x => v (u,x)) (Icc l k) ≤ ENNReal.ofReal (P k-P l) ∧
      eVariationOn P (Icc l k) ≤ ENNReal.ofReal (P k-P l) := by
  obtain ⟨δ,η,hδ,hη,H⟩ := classical_region hg hC hr
  obtain ⟨δ',η',B,hδ',hη',hB,H'⟩ := behind_bv hg hC hr
  refine ⟨min δ δ',min η η',B,lt_min hδ hδ',lt_min hη hη',hB,?_⟩
  intro n j b c D G a h he hn hc hc' hc₀ hb hb' hu₀ hs d r
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb'
  have ha := mul_le_mul_of_nonneg_right (min_le_left δ δ') hb.le
  have ha' := mul_le_mul_of_nonneg_right (min_le_right δ δ') hb.le
  obtain ⟨q,v,ht,hv,hbck,htail,hreg,hend,heul,hslice⟩ :=
    H h he hn hc hc' hc₀ hb h₁ (hu₀.trans ha) (hs.trans ha)
  refine ⟨q,v,ht,hv,hbck,htail,hreg,hend,heul,?_⟩
  intro l k u hl hk hu hu'
  exact ⟨H' h he hn hc hc' hc₀ hb h₂ (hu₀.trans ha') (hs.trans ha') ht
    (fun p hp => (hv p hp).1) hl hk hu hu',hslice hl hk hu hu'⟩

end Glass.ForwardGrid

