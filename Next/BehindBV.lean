import Next.SliceSize
import Next.GasVariation

open Real Set
namespace Glass.ForwardGrid
variable {γ : ℝ}

set_option maxHeartbeats 500000 in
theorem behind_bv (hg : 1 < γ) {C R : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ R) :
    ∃ δ η B : ℝ, 0 < δ ∧ 0 < η ∧ 0 < B ∧ ∀ {n j : ℕ} {b c D : ℝ}
      {G : ForwardGrid n c b} {a : G.Input},
    G.Ready R a → G.Estimates γ C D j → 0 < n → 0 < c → c ≤ 1 → 2*c ≤ beta γ/160 → 0 < b → b ≤ η →
    ‖G.u a.x 0‖ + C*c^5*b^7 ≤ δ*b →
    2 * (R*b^6) + |G.out a.x 0 - (entropy γ (reference γ) + jump γ b)| ≤ δ*b →
    let d := 1/chi γ b
    let r := (1-b/64)/chi γ b
    ∀ {q v : Tilt.Plane → ℝ},
      (∀ x, (q (4+d*(1-x),x),v (4+d*(1-x),x)) = outgoingPair hg (a.param x)) →
      (∀ p ∈ Tilt.strip 1 1 4 12 d r, Tilt.SmoothAt γ q v (fun x => a.S x-a.z) p) →
      ∀ {l k u : ℝ}, l ≤ k → k ≤ 1 → 4+d*(1-l) ≤ u → u ≤ 8 →
        eVariationOn (a.behind γ q v u) (Icc l k) ≤ ENNReal.ofReal (B*b^6) := by
  obtain ⟨δ,η,L,hδ,hη,hL,H⟩ := behind_size hg hC hr
  obtain ⟨δ',η',hδ',hη',H'⟩ := propagation_from_data hg hC hr
  let M := 1+δ+|entropy γ (reference γ)|+jump γ 1
  let A := max (2*L) M
  have hA : 0 ≤ A := le_trans (by positivity) (le_max_left _ _)
  obtain ⟨K,hK,hvar⟩ := gas_variation γ A hA
  refine ⟨min δ δ',min η (min η' (1/4)),K*(4*L+R),lt_min hδ hδ',
    lt_min hη (lt_min hη' (by norm_num)),by positivity,?_⟩
  intro n j b c D G a h he hn hc hc' hc₀ hb hb' hu hs d r q v ht hsol l k u hl hk h₁ h₂
  simp only [le_min_iff] at hb'
  have ha := mul_le_mul_of_nonneg_right (min_le_left δ δ') hb.le
  have ha' := mul_le_mul_of_nonneg_right (min_le_right δ δ') hb.le
  obtain ⟨Q,V,hQV,hz⟩ := H h he hn hc hc' hc₀ hb hb'.1 (hu.trans ha) (hs.trans ha) ht hsol
  obtain ⟨_,_,_,hprop⟩ := H' h he hn hc hc' hc₀ hb hb'.2.1 (hu.trans ha') (hs.trans ha') ht hsol
  obtain ⟨_,hv,hP⟩ := hprop hl hk h₁ h₂
  have hb₁ : b ≤ 1 := by linarith only [hb'.2.2]
  obtain ⟨hr',_,hd⟩ := speed_window hg hb hb'.2.2
  obtain ⟨hbox,hsize⟩ := slice_size hr' hd hb hb₁ hL hQV hz hl hk h₁ h₂
  have hsmall := ENNReal.ofReal_le_ofReal hsize
  have h₃ (x : ℝ) : |a.S x-a.z| ≤ A := by
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le (a.param x).2).trans ((norm_snd_le (a.param x)).trans
      ((h.param_bound he hg hn hr hb hb₁ hδ (hu.trans ha) (hs.trans ha) x).trans (le_max_right _ _)))
  have hLA : 2*L ≤ A := le_max_left _ _
  rw [show K*(4*L+R)*b^6 = K*(2*L*b^6+2*L*b^6+R*b^6) by ring]
  exact hvar (fun x => q (u,x)) (fun x => v (u,x)) (fun x => a.S x-a.z) (Icc l k)
    _ _ _ (by positivity) (by positivity) (by positivity)
    (fun x hx => ⟨(hbox x hx).1.trans hLA,(hbox x hx).2.trans hLA,h₃ x⟩)
    (hP.trans hsmall) (hv.trans hsmall) (h.entropy_variation _)

end Glass.ForwardGrid

