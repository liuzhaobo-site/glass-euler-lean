import Next.TraceThreshold

open Real Set
namespace Glass.ForwardGrid

variable {γ : ℝ}

/-- Constants are chosen before the resolution, trial and incoming
data. The input speed margin r must already hold on the portion
of the solution considered. The improved bound is uniform in r. -/
theorem speed_margin (hg : 1 < γ) {C R : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ R) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∀ {n j : ℕ} {b c D : ℝ}
      {G : ForwardGrid n c b} {a : G.Input},
    G.Ready R a → G.Estimates γ C D j → 0 < n → 0 < c → c ≤ 1 → 0 < b → b ≤ η →
    ‖G.u a.x 0‖ + C*c^5*b^7 ≤ δ*b →
    2 * (R*b^6) + |G.out a.x 0 - (entropy γ (reference γ) + jump γ b)| ≤ δ*b →
    ∀ {l t T r : ℝ} {q v : Tilt.Plane → ℝ}, 0 < r → r < 1/chi γ b →
    (∀ x ≤ 1, (q (t-1/chi γ b*(x-l),x),v (t-1/chi γ b*(x-l),x)) =
      outgoingPair hg (a.param x)) →
    (∀ p ∈ Tilt.strip l 1 t T (1/chi γ b) r,
      Tilt.AcousticAt γ q v (fun x => a.S x-a.z) p ∧
      1 / Tilt.sound γ q (fun x => a.S x-a.z) p < r) →
    ∀ p ∈ Tilt.strip l 1 t T (1/chi γ b) r,
      1 / Tilt.sound γ q (fun x => a.S x-a.z) p < (1-b/32)/chi γ b := by
  obtain ⟨δ,hδ,hnear⟩ := strength_near hg
  let M := 1+δ+|entropy γ (reference γ)|+jump γ 1
  obtain ⟨L,m,hL,hm,hrc⟩ := initial_rectangle hg M C R hC hr
  obtain ⟨η,hη,h₀,hsm⟩ := rectangle_small hg hL hm
  refine ⟨δ,η,hδ,hη,?_⟩
  intro n j b c D G a h he hn hc hc' hb hb' hu hs l t T r q v hr' hrd ht hsol
  have hb₁ := hb'.trans h₀
  have hb₂ : b ≤ 1 := by linarith
  have hM := h.param_bound he hg hn hr hb hb₂ hδ hu hs
  have hrect := hrc h he hc hc' hb hb₂ hM
  obtain ⟨h₁,h₂⟩ := hsm b hb hb'
  let V := outgoingPair hg (a.param 0)
  have hant : Antitone (fun x => a.S x-a.z) := fun _ _ hxy =>
    sub_le_sub (h.2.2.1 hxy) le_rfl
  refine Tilt.tighten_speed (q₀ := V.1) (v₀ := V.2)
    hg hr' hrd (half_pos hm) hant hb hb₁ h₂ hsol ?_ ?_ ?_
  · intro p _
    exact h₁.trans (hrect p.1 0).1
  · intro i p hp hΓ
    have ht' := ht p.1 hp.1
    rw [hΓ] at ht'
    unfold Tilt.deviation
    rw [show q (p.2,p.1) = _ from congrArg Prod.fst ht',
      show v (p.2,p.1) = _ from congrArg Prod.snd ht']
    exact (hrect p.1 0).2 i
  · intro x hx
    obtain ⟨hq,hS⟩ := h.bounds he hn hr x
    have hd := (hnear hb hb₁ (hq.trans hu) (hS.trans hs)).2
    let z := (middleInterp (G.u a.x) x).1
    let w := a.S x-a.z
    have hp : q (t-1/chi γ b*(x-l),x) = fixedLogP hg b z w :=
      congrArg Prod.fst (ht x hx)
    refine ⟨fixedStrength hg b z w,hd,?_⟩
    rw [hp]
    have hq' := (fixedLogP_iff hg b z w (fixedLogP hg b z w)).mpr rfl
    rw [show z-fixedLogP hg b z w = -fixedStrength hg b z w by unfold fixedLogP; ring] at hq'
    exact hq'

end Glass.ForwardGrid
