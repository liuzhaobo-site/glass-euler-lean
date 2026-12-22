import Next.StripClassical
import Next.InitialMinimum

open Set Real
namespace Glass.ForwardGrid
variable {γ : ℝ}

set_option maxHeartbeats 700000 in
theorem classical_region (hg : 1 < γ) {C R : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ R) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∀ {n j : ℕ} {b c D : ℝ}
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
      MonotoneOn P (Icc l k) ∧
      eVariationOn (fun x => v (u,x)) (Icc l k) ≤ ENNReal.ofReal (P k-P l) ∧
      eVariationOn P (Icc l k) ≤ ENNReal.ofReal (P k-P l) := by
  obtain ⟨δ,η,hδ,hη,H⟩ := strip_classical hg hC hr
  obtain ⟨δ',η',hδ',hη',H'⟩ := propagation_from_data hg hC hr
  obtain ⟨δ₀,hδ₀,H₀⟩ := pair_sign hg
  refine ⟨min δ (min δ' δ₀), min η (min η' (1/4)),
    lt_min hδ (lt_min hδ' hδ₀),lt_min hη (lt_min hη' (by norm_num)),?_⟩
  intro n j b c D G a h he hn hc hc' hc₀ hb hb' hu hs d r
  simp only [le_min_iff] at hb'
  have ha := mul_le_mul_of_nonneg_right (min_le_left δ (min δ' δ₀)) hb.le
  have ha' := mul_le_mul_of_nonneg_right (min_le_right δ (min δ' δ₀)) hb.le
  have ha₁ := ha'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hb.le)
  have ha₂ := ha'.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hb.le)
  obtain ⟨q,v,ht,hv⟩ := H h he hn hc hc' hc₀ hb hb'.1 (hu.trans ha) (hs.trans ha)
  obtain ⟨hbehind,hrest⟩ := H' h he hn hc hc' hc₀ hb hb'.2.1
    (hu.trans ha₁) (hs.trans ha₁) ht (fun p hp => (hv p hp).1)
  have hsign := H₀ h he hn hr hb hb'.2.2 hc₀ (hu.trans ha₂) (hs.trans ha₂)
  obtain ⟨hr',_,hd⟩ := speed_window hg hb hb'.2.2
  refine ⟨q,v,ht,hv,hbehind,hbehind.tail_region h hr' hd (inv_chi_le hg hb),?_,hrest⟩
  intro S W
  have sub : Tilt.strip 1 1 4 8 d r ⊆ Tilt.strip 1 1 4 12 d r :=
    fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans (sub_le_sub (by norm_num) le_rfl)⟩
  obtain ⟨m,hatt,hlo⟩ := Tilt.initial_minimum (S := S) (q := q) (v := v)
    hg hr' hd (fun p hp => hv p (sub hp))
  have hreg := hbehind.region h hr' hd hsign
  have hm : m ≤ 0 := by
    obtain ⟨i,x,hx,hl,heq⟩ := hatt
    have hbnd := (hreg (x,4-d*(x-1)) ⟨hx,le_rfl,hl⟩).2 (min m 0) (min_le_right _ _)
      (fun i y hy hu => (min_le_left _ _).trans (hlo i y hy hu)) i
    exact heq.ge.trans hbnd.1.2
  exact ⟨m,hm,hatt,fun p hp => ⟨(hreg p hp).1,(hreg p hp).2 m hm hlo⟩⟩

end Glass.ForwardGrid

