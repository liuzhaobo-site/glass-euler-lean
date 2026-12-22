import Next.WedgeRange

open Real Set Metric
open scoped ContDiff
namespace Glass.ForwardGrid
variable {γ : ℝ}

set_option maxHeartbeats 400000 in
theorem safe_data (hg : 1 < γ) {C R : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ R) :
    ∃ δ η K κ L : ℝ, 0 < δ ∧ 0 < η ∧ 0 < K ∧ 0 < κ ∧ 0 < L ∧
    ∀ {n j : ℕ} {c b D : ℝ} {G : ForwardGrid n c b} {a : G.Input},
    G.Ready R a → G.Estimates γ C D j → 0 < n → 0 < c → c ≤ 1 → 0 < b → b ≤ η →
    ‖G.u a.x 0‖ + C*c^5*b^7 ≤ δ*b →
    2*(R*b^6) + |G.out a.x 0 - (entropy γ (reference γ) + jump γ b)| ≤ δ*b →
    let U := fun x => postMap hg (a.param x)
    let V := fun x => tiltMap hg (a.param x)
    ∃ e : OpenPartialHomeomorph State State, (∀ x, e x = gammaFlux γ b x) ∧
      closedBall (V (-1/4)) (κ*b^2) ⊆ e.target ∧
      (∀ y ∈ e.target, Physical γ (e.symm y) ∧ ContDiffAt ℝ 1 e.symm y ∧
        ‖fderiv ℝ e.symm y‖ ≤ K/b) ∧
      (∀ y ∈ closedBall (V (-1/4)) (κ*b^2),
        TiltStrict γ b e.symm y ∧ ContDiffAt ℝ ∞ (flux γ ∘ e.symm) y) ∧
      ContDiff ℝ ∞ V ∧
      (∀ k : ℕ, ∃ M : ℝ, ∀ x, ‖iteratedDeriv k V x‖ ≤ M) ∧
      (∀ x ≤ -1/4, V x = V (-1/4)) ∧ (∀ x ≥ 5/4, V x = V (5/4)) ∧
      (∀ x, U x ∈ e.source ∧ V x ∈ closedBall (V (-1/4)) (κ*b^2/2) ∧
        e.symm (V x) = U x ∧ ∀ y, dist (V x) (V y) ≤ L*b^6) ∧
      ∀ {T : ℝ} {Y : Tilt.Plane → State}, (∀ x, Y (0,x) = V x) →
      (∀ w ∈ wedge T (1/chi γ b) ((1-b/64)/chi γ b),
        Y w ∈ e.target ∧ Tilt.TiltedAt γ e.symm Y w) →
      ∀ w ∈ wedge T (1/chi γ b) ((1-b/64)/chi γ b),
        Y w ∈ closedBall (V (-1/4)) (κ*b^2/2) := by
  obtain ⟨δ,η,K,κ,L,hδ,hη,hK,hκ,hL,hd⟩ := cauchy_data hg hC hr
  obtain ⟨δ',η',A,hδ',hη',hA,hwr⟩ := wedge_range hg hC hr
  obtain ⟨η'',hη'',hsm⟩ := tilt_scale one_pos (half_pos hκ) (add_pos hA hL)
  refine ⟨min δ δ',min η (min η' (min η'' 1)),K,κ,L,lt_min hδ hδ',
    lt_min hη (lt_min hη' (lt_min hη'' one_pos)),hK,hκ,hL,?_⟩
  intro n j c b D G a h he hn hc hc' hb hb' hu hs U V
  obtain ⟨h₁,h₂,h₃,h₄⟩ := show b ≤ η ∧ b ≤ η' ∧ b ≤ η'' ∧ b ≤ 1 by
    simpa only [le_min_iff] using hb'
  have hl := mul_le_mul_of_nonneg_right (min_le_left δ δ') hb.le
  have hl' := mul_le_mul_of_nonneg_right (min_le_right δ δ') hb.le
  obtain ⟨e,heq,htgt,hreg,hstr,hv,hit,hleft,hright,hi⟩ :=
    hd h he hn hc hc' hb h₁ (hu.trans hl) (hs.trans hl)
  refine ⟨e,heq,htgt,hreg,hstr,hv,hit,hleft,hright,hi,?_⟩
  intro T Y hY hsol w hw
  have hw' := hwr (G := G) (a := a) (T := T) (e := e) (Y := Y)
    h he hn hc hc' hb h₂ (hu.trans hl') (hs.trans hl') heq
    (fun y hy => ⟨(hreg y hy).1,(hreg y hy).2.1⟩)
    (fun x => (hi x).2.2.1) hY hsol w hw
  rw [hY] at hw'
  apply mem_closedBall.mpr
  refine (dist_triangle (Y w) (V w.2) (V (-1/4))).trans
    ((add_le_add hw' ((hi w.2).2.2.2 (-1/4))).trans ?_)
  rw [← add_mul, ← div_mul_eq_mul_div]
  exact (hsm b hb h₄ h₃).2

end Glass.ForwardGrid
