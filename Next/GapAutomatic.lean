import Next.TiltCompare
import Next.TraceMargin
import Next.TiltFirst

open Real Set
namespace Glass.ForwardGrid

variable {γ : ℝ}

theorem speed_from_data (hg : 1 < γ) {C R : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ R) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∀ {n j : ℕ} {b c D : ℝ}
      {G : ForwardGrid n c b} {a : G.Input},
    G.Ready R a → G.Estimates γ C D j → 0 < n → 0 < c → c ≤ 1 → 0 < b → b ≤ η →
    ‖G.u a.x 0‖ + C*c^5*b^7 ≤ δ*b →
    2 * (R*b^6) + |G.out a.x 0 - (entropy γ (reference γ) + jump γ b)| ≤ δ*b →
    ∀ {t T r : ℝ} {q v : Tilt.Plane → ℝ}, 0 < r → (1-b/32)/chi γ b < r → r < 1/chi γ b →
    (∀ x ≤ 1, (q (t-1/chi γ b*(x-1),x),v (t-1/chi γ b*(x-1),x)) =
      outgoingPair hg (a.param x)) →
    (∀ p ∈ Tilt.strip 1 1 t T (1/chi γ b) r,
      Tilt.SmoothAt γ q v (fun x => a.S x-a.z) p) →
    ∀ p ∈ Tilt.strip 1 1 t T (1/chi γ b) r,
      1 / Tilt.sound γ q (fun x => a.S x-a.z) p < (1-b/32)/chi γ b := by
  obtain ⟨δ,hδ,hnear⟩ := strength_near hg
  obtain ⟨δ',η,hδ',hη,hmargin⟩ := speed_margin hg hC hr
  refine ⟨min δ δ',min η (1/4),lt_min hδ hδ',lt_min hη (by norm_num),?_⟩
  intro n j b c D G a h he hn hc hc' hb hb' hu hs t T r q v hr' hk hrd ht hsol
  obtain ⟨hη',hb₁⟩ := le_min_iff.mp hb'
  have hδ₁ := mul_le_mul_of_nonneg_right (min_le_left δ δ') hb.le
  have hδ₂ := mul_le_mul_of_nonneg_right (min_le_right δ δ') hb.le
  let S := fun z => a.S z-a.z
  let d := 1/chi γ b
  have hcont : ContinuousOn (fun p => 1 / Tilt.sound γ q S p) (Tilt.strip 1 1 t T d r) := by
    intro p hp
    have hreg := (hsol p hp).2
    exact (Tilt.regular_speed (S := S) (q := q) (p := p) hg hreg.1 hreg.2 true).continuousAt.continuousWithinAt
  have hstart : ∀ p ∈ Tilt.strip 1 1 t T d r, t-d*(p.1-1) = p.2 →
      1 / Tilt.sound γ q S p < r := by
    intro p hp heq
    obtain ⟨hq,hS⟩ := h.bounds he hn hr p.1
    have hd := (hnear hb hb₁ (hq.trans (hu.trans hδ₁)) (hS.trans (hs.trans hδ₁))).2
    let z := (middleInterp (G.u a.x) p.1).1
    let w := S p.1
    have hp' : q (p.2,p.1) = fixedLogP hg b z w := by
      have hz : q (t-d*(p.1-1),p.1) = fixedLogP hg b z w :=
        congrArg Prod.fst (ht p.1 hp.1)
      rw [heq] at hz
      exact hz
    have hq' := (fixedLogP_iff hg b z w (fixedLogP hg b z w)).mpr rfl
    rw [show z-fixedLogP hg b z w = -fixedStrength hg b z w by unfold fixedLogP; ring] at hq'
    unfold Tilt.sound
    rw [hp']
    exact lt_trans (Tilt.improved_gap hg hb hb₁ ((half_pos hb).trans_le hd.1)
      hd.1 hd.2 hq' (by rw [sub_self]; positivity)) hk
  have himp (u : ℝ) (hu' : u ≤ T)
      (hf : ∀ p ∈ Tilt.strip 1 1 t u d r, 1 / Tilt.sound γ q S p < r) :
      ∀ p ∈ Tilt.strip 1 1 t u d r, 1 / Tilt.sound γ q S p < (1-b/32)/chi γ b := by
    apply hmargin h he hn hc hc' hb hη' (hu.trans hδ₂) (hs.trans hδ₂) hr' hrd ht
    intro p hp
    have hp' : p ∈ Tilt.strip 1 1 t T d r :=
      ⟨hp.1,hp.2.1,hp.2.2.trans (sub_le_sub hu' le_rfl)⟩
    exact ⟨(hsol p hp').1,hf p hp⟩
  exact himp T le_rfl (Tilt.strip_first hr' hrd hk hcont hstart himp)

end Glass.ForwardGrid
