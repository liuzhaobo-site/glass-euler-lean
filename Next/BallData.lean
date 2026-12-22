import Next.SafeData
import Next.WedgeFirst

open Real Set Metric
open scoped ContDiff
namespace Glass.ForwardGrid
variable {γ : ℝ}

set_option maxHeartbeats 400000 in
theorem ball_data (hg : 1 < γ) {C R : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ R) :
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
      ContinuousOn Y (wedge T (1/chi γ b) ((1-b/64)/chi γ b)) →
      (∀ w ∈ wedge T (1/chi γ b) ((1-b/64)/chi γ b),
        Y w ∈ ball (V (-1/4)) (κ*b^2) → Tilt.TiltedAt γ e.symm Y w) →
      ∀ w ∈ wedge T (1/chi γ b) ((1-b/64)/chi γ b),
        Y w ∈ closedBall (V (-1/4)) (κ*b^2/2) := by
  obtain ⟨δ,η,K,κ,L,hδ,hη,hK,hκ,hL,hsafe⟩ := safe_data hg hC hr
  refine ⟨δ,min η (1/4),K,κ,L,hδ,lt_min hη (by norm_num),hK,hκ,hL,?_⟩
  intro n j c b D G a h he hn hc hc' hb hb' hu hs U V
  obtain ⟨hη',hb₁⟩ := le_min_iff.mp hb'
  obtain ⟨hr',_,hrd⟩ := speed_window hg hb hb₁
  obtain ⟨e,heq,htgt,hreg,hstr,hv,hit,hleft,hright,hi,hconf⟩ :=
    hsafe h he hn hc hc' hb hη' hu hs
  refine ⟨e,heq,htgt,hreg,hstr,hv,hit,hleft,hright,hi,?_⟩
  intro T Y hY hcY hsol
  refine wedge_first hr' hrd (by positivity) hcY ?_ ?_
  · intro x
    rw [hY]
    exact (hi x).2.1
  intro u hu' hmem
  apply hconf (T := u) (Y := Y) hY
  intro w hw
  exact ⟨htgt (ball_subset_closedBall (hmem w hw)),hsol w (wedge_mono hu' hw) (hmem w hw)⟩

end Glass.ForwardGrid
