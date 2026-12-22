import Next.ClassicalBV
import Next.BehindTime

open Real Set MeasureTheory
namespace Glass.ForwardGrid

set_option maxHeartbeats 550000 in
/-- Common outgoing slices have a time Lipschitz bound uniform in the
resolution and the choice of the classical solution. -/
theorem uniform_time {γ : ℝ} (hg : 1 < γ) {C R : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ R) :
    ∃ δ η B : ℝ, 0 < δ ∧ 0 < η ∧ 0 < B ∧ ∀ {n j : ℕ} {b c D : ℝ}
      {G : ForwardGrid n c b} {a : G.Input},
    G.Ready R a → G.Estimates γ C D j → 0 < n → 0 < c → c ≤ 1 → 2*c ≤ beta γ/160 → 0 < b → b ≤ η →
    ‖G.u a.x 0‖ + C*c^5*b^7 ≤ δ*b →
    2 * (R*b^6) + |G.out a.x 0 - (entropy γ (reference γ) + jump γ b)| ≤ δ*b →
    let d := 1/chi γ b
    let r := (1-b/64)/chi γ b
    ∀ {q v : Tilt.Plane → ℝ},
      (∀ x, (q (4+d*(1-x),x),v (4+d*(1-x),x)) = outgoingPair hg (a.param x)) →
      (∀ p ∈ Tilt.strip 1 1 4 12 d r, Tilt.SmoothAt γ q v (fun x => a.S x-a.z) p ∧
        ContDiffAt ℝ 1 v (p.2,p.1)) →
      ∀ {l k s t : ℝ}, l ≤ k → k ≤ 1 → 4+d*(1-l) ≤ s → s ≤ t → t ≤ 8 →
        (∫ x in Icc l k, ‖a.behind γ q v t x - a.behind γ q v s x‖) ≤ B*b^6*(t-s) := by
  obtain ⟨δ,η,L,hδ,hη,hL,H⟩ := behind_size hg hC hr
  obtain ⟨δ',η',hδ',hη',H'⟩ := behind_from_data hg hC hr
  obtain ⟨δ₀,hδ₀,H₀⟩ := pair_sign hg
  let M := 2+2*L+exp (2*L)
  have hM : 0 < M := by unfold M; positivity
  refine ⟨min δ (min δ' δ₀),min η (min η' (1/4)),M*(2*L),lt_min hδ (lt_min hδ' hδ₀),
    lt_min hη (lt_min hη' (by norm_num)),by positivity,?_⟩
  intro n j b c D G a h he hn hc hc' hc₀ hb hb' hu hs d r q v ht hv l k s t hl hk h₁ hst h₂
  simp only [le_min_iff] at hb'
  have ha := mul_le_mul_of_nonneg_right (min_le_left δ (min δ' δ₀)) hb.le
  have ha' := mul_le_mul_of_nonneg_right (min_le_right δ (min δ' δ₀)) hb.le
  have ha₁ := ha'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hb.le)
  have ha₂ := ha'.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hb.le)
  obtain ⟨Q,V,hQV,hz⟩ := H h he hn hc hc' hc₀ hb hb'.1 (hu.trans ha) (hs.trans ha)
    ht (fun p hp => (hv p hp).1)
  obtain ⟨hr',hd,hbe⟩ := H' h he hn hc hc' hb hb'.2.1 (hu.trans ha₁) (hs.trans ha₁)
    ht (fun p hp => (hv p hp).1)
  have hsign := H₀ h he hn hr hb hb'.2.2 hc₀ (hu.trans ha₂) (hs.trans ha₂)
  have hb₁ : b ≤ 1 := by linarith only [hb'.2.2]
  have hslice (u : ℝ) (hu' : u ∈ Icc s t) :=
    slice_size hr' hd hb hb₁ hL hQV hz hl hk (h₁.trans hu'.1) (hu'.2.trans h₂)
  rw [mul_assoc M (2*L) (b^6)]
  refine Tilt.behind_time (S := fun x => a.S x-a.z) (q := q) (v := v) hg hl hst hM.le
    ?_ (fun u hu' => (hslice u hu').2)
  intro u hu' x hx
  have hp : (x,u) ∈ Tilt.strip 1 1 4 8 d r := by
    refine ⟨hx.2.trans hk,?_,?_⟩
    · linarith only [h₁,hu'.1,mul_le_mul_of_nonneg_left hx.1 (hr'.trans hd).le]
    · linarith only [h₂,hu'.2,mul_le_mul_of_nonneg_left (hx.2.trans hk) hr'.le]
  have hp' : (x,u) ∈ Tilt.strip 1 1 4 12 d r :=
    ⟨hp.1,hp.2.1,hp.2.2.trans (sub_le_sub (by norm_num) le_rfl)⟩
  have hcpos : 0 < Tilt.sound γ q (fun y => a.S y-a.z) (x,u) := acousticC_pos hg _ _
  have hc₁ : 1 ≤ Tilt.sound γ q (fun y => a.S y-a.z) (x,u) := by
    have hlt := (hbe.strip hd x hp.1 u hp.2).2.trans (hd.trans_le (inv_chi_le hg hb))
    simpa using ((div_lt_iff₀ hcpos).mp hlt).le
  obtain ⟨hq',hv'⟩ := (hslice u hu').1 x hx
  exact ⟨(hv _ hp').1,(hv _ hp').2,
    (le_mul_of_one_le_left (abs_nonneg _) hc₁).trans (hbe.region h hr' hd hsign _ hp).1,
    add_le_add (add_le_add le_rfl hv') (exp_le_exp.mpr ((le_abs_self _).trans hq'))⟩

end Glass.ForwardGrid
