import Next.StripRange
import Next.GapAutomatic

/-! §6.2. Uniform control of the acoustic variables relative to the
outgoing trace at the same material position. -/
open Real Set
namespace Glass.ForwardGrid

variable {γ : ℝ}

theorem physical_range (hg : 1 < γ) {C R : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ R) :
    ∃ δ η L : ℝ, 0 < δ ∧ 0 < η ∧ 0 < L ∧ ∀ {n j : ℕ} {b c D : ℝ}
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
      dist (q (p.2,p.1),v (p.2,p.1)) (outgoingPair hg (a.param p.1)) ≤ L*b^6 := by
  obtain ⟨δ,η,hδ,hη,hgap⟩ := speed_from_data hg hC hr
  let M := 1+δ+|entropy γ (reference γ)|+jump γ 1
  obtain ⟨L,m,hL,hm,hrc⟩ := initial_rectangle hg M C R hC hr
  obtain ⟨η',hη',h₀,hsm⟩ := rectangle_small hg hL hm
  let K := max (2*L/(alpha γ*(m/2))) (2*L)
  refine ⟨δ,min η η',K,hδ,lt_min hη hη',lt_of_lt_of_le (by positivity) (le_max_right _ _),?_⟩
  intro n j b c D G a h he hn hc hc' hb hb' hu hs t T r q v hr' hk hrd ht hsol p hp
  obtain ⟨hb₁,hb₂⟩ := le_min_iff.mp hb'
  have hb₃ : b ≤ 1 := by linarith only [hb₂,h₀]
  have hM := h.param_bound he hg hn hr hb hb₃ hδ hu hs
  have hrect := hrc h he hc hc' hb hb₃ hM
  have hsp := hgap h he hn hc hc' hb hb₁ hu hs hr' hk hrd ht hsol
  have hant : Antitone (fun x => a.S x-a.z) := fun _ _ hxy =>
    sub_le_sub (h.2.2.1 hxy) le_rfl
  let V := outgoingPair hg (a.param 0)
  have hinit : ∀ i, ∀ z ∈ Tilt.strip 1 1 t T (1/chi γ b) r, t-1/chi γ b*(z.1-1) = z.2 →
      |Tilt.deviation γ V.1 V.2 q v (fun x => a.S x-a.z) i z| ≤ L*b^6 := by
    intro i z hz hΓ
    have ht' := ht z.1 hz.1
    rw [hΓ] at ht'
    unfold Tilt.deviation
    rw [show q (z.2,z.1) = _ from congrArg Prod.fst ht',
      show v (z.2,z.1) = _ from congrArg Prod.snd ht']
    exact (hrect z.1 0).2 i
  obtain ⟨hv,hq⟩ := Tilt.strip_range hg hr' hrd (half_pos hm) hant
    (fun z hz => ⟨(hsol z hz).1,(hsp z hz).trans hk⟩)
    (fun z _ => (hsm b hb hb₂).1.trans (hrect z.1 0).1) hinit p hp
  rw [← ht p.1 hp.1,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  refine max_le (hq.trans ?_) (hv.trans ?_)
  · rw [← mul_assoc,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end Glass.ForwardGrid
