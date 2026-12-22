import Next.LiftStrip
import Next.PhysicalRange
import Next.GasTiltRange
import Next.WideStrip

open Set Real Metric
namespace Glass.ForwardGrid
variable {γ : ℝ}

theorem wedge_preimage {T r d : ℝ} {w : Tilt.Plane} (h : w ∈ wedge T d r) :
    ∃ p ∈ Tilt.strip 1 1 4 T d r, Tilt.shift d (p.2,p.1) = w := by
  refine ⟨(w.2,w.1+(4+d*(1-w.2))),⟨h.1,?_,?_⟩,?_⟩
  · dsimp
    linarith only [h.2.1]
  · dsimp
    linarith only [h.2.2]
  · simp [Tilt.shift]

set_option maxHeartbeats 450000 in
theorem wedge_range (hg : 1 < γ) {C R : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ R) :
    ∃ δ η K : ℝ, 0 < δ ∧ 0 < η ∧ 0 < K ∧ ∀ {n j : ℕ} {c b D : ℝ}
    {G : ForwardGrid n c b} {a : G.Input},
    G.Ready R a → G.Estimates γ C D j → 0 < n → 0 < c → c ≤ 1 → 0 < b → b ≤ η →
    ‖G.u a.x 0‖ + C*c^5*b^7 ≤ δ*b →
    2*(R*b^6) + |G.out a.x 0 - (entropy γ (reference γ) + jump γ b)| ≤ δ*b →
    let d := 1/chi γ b
    let r := (1-b/64)/chi γ b
    ∀ {T : ℝ} {e : OpenPartialHomeomorph State State}, (∀ x, e x = gammaFlux γ b x) →
    (∀ y ∈ e.target, Physical γ (e.symm y) ∧ ContDiffAt ℝ 1 e.symm y) →
    (∀ x, e.symm (tiltMap hg (a.param x)) = postMap hg (a.param x)) →
    ∀ {Y : Tilt.Plane → State}, (∀ x, Y (0,x) = tiltMap hg (a.param x)) →
    (∀ w ∈ wedge T d r, Y w ∈ e.target ∧ Tilt.TiltedAt γ e.symm Y w) →
    ∀ w ∈ wedge T d r, dist (Y w) (Y (0,w.2)) ≤ K*b^6 := by
  obtain ⟨δ,η,L,hδ,hη,hL,hpr⟩ := physical_range hg hC hr
  let M := 1+δ+|entropy γ (reference γ)|+jump γ 1
  obtain ⟨K,hK,hgas⟩ := stateTilt_range hg (M := M) hL
  refine ⟨δ,min η (1/4),K,hδ,lt_min hη (by norm_num),hK,?_⟩
  intro n j c b D G a h he hn hc hc' hb hb' hu hs d r T e heq hreg hi Y hY hsol w hw
  obtain ⟨hη',hb₀⟩ := le_min_iff.mp hb'
  have hb₁ : b ≤ 1 := by linarith only [hb₀]
  obtain ⟨hr',hmid,hrd⟩ := speed_window hg hb hb₀
  obtain ⟨ht,hstrip⟩ := lift_strip hg h heq hreg hi hY hsol
  let U := e.symm ∘ Y ∘ Tilt.shift d
  let q := Tilt.logP γ U
  let v := Tilt.vel U
  obtain ⟨p,hp,rfl⟩ := wedge_preimage hw
  have hline : ∀ x ≤ 1, (q (4-1/chi γ b*(x-1),x),v (4-1/chi γ b*(x-1),x)) =
      outgoingPair hg (a.param x) := by
    intro x _
    rw [show 4-1/chi γ b*(x-1) = 4+d*(1-x) by unfold d; ring]
    exact ht x
  have hdist := hpr (G := G) (a := a) (T := T) (q := q) (v := v) h he hn hc hc' hb hη' hu hs hr' hmid hrd hline
    (fun z hz => (hstrip z hz).1) p hp
  rw [← (hstrip p hp).2.2,hY]
  change dist (stateTilt γ b ((q (p.2,p.1),v (p.2,p.1)),a.S p.1-a.z))
    (tiltMap hg (a.param p.1)) ≤ K*b^6
  exact hgas (a.param p.1) (h.param_bound he hg hn hr hb hb₁ hδ hu hs _) hb hb₁ (q (p.2,p.1), v (p.2,p.1)) hdist

end Glass.ForwardGrid
