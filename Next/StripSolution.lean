import Next.LocalStep
import Next.Apriori
import Next.SpeedLimit

open Set Real Metric
open scoped ContDiff
namespace Glass

/-- Open local well-posedness task, specialized to the transformed Euler flux.
This definition does not assert the existence of a solution. -/
def TiltRestart : Prop :=
  ∀ γ : ℝ, 1 < γ → ∀ b : ℝ, 0 < b → b ≤ 1/4 →
  let d := 1/chi γ b
  let r := (1-b/64)/chi γ b
  ∀ (e : OpenPartialHomeomorph State State) (V : ℝ → State) (ρ : ℝ), 0 < ρ →
    (∀ x, e x = gammaFlux γ b x) →
    closedBall (V (-1/4)) ρ ⊆ e.target →
    (∀ y ∈ e.target, Physical γ (e.symm y) ∧ ContDiffAt ℝ 1 e.symm y) →
    (∀ y ∈ closedBall (V (-1/4)) ρ,
        TiltStrict γ b e.symm y ∧ ContDiffAt ℝ ∞ (flux γ ∘ e.symm) y) →
    ContDiff ℝ ∞ V →
    (∀ k : ℕ, ∃ M : ℝ, ∀ x, ‖iteratedDeriv k V x‖ ≤ M) →
    (∀ x ≤ -1/4, V x = V (-1/4)) → (∀ x ≥ 5/4, V x = V (5/4)) →
    (∀ x, V x ∈ closedBall (V (-1/4)) (ρ/2) ∧
      1 / EulerSound γ (e.symm (V x)) < (1-b/32)/chi γ b) →
    ForwardGrid.local_step γ b d r ρ e.symm V

namespace ForwardGrid
variable {γ : ℝ}

set_option maxHeartbeats 750000 in
theorem strip_solution (hlocal : TiltRestart) (hg : 1 < γ) {C R : ℝ}
    (hC : 0 ≤ C) (hr : 0 ≤ R) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧
    ∀ {n j : ℕ} {c b D : ℝ} {G : ForwardGrid n c b} {a : G.Input},
    G.Ready R a → G.Estimates γ C D j → 0 < n → 0 < c → c ≤ 1 → 2*c ≤ beta γ/160 → 0 < b → b ≤ η →
    ‖G.u a.x 0‖ + C*c^5*b^7 ≤ δ*b →
    2*(R*b^6) + |G.out a.x 0 - (entropy γ (reference γ) + jump γ b)| ≤ δ*b →
    let d := 1/chi γ b
    let r := (1-b/64)/chi γ b
    ∃ q v : Tilt.Plane → ℝ,
      (∀ x, (q (4+d*(1-x),x),v (4+d*(1-x),x)) = outgoingPair hg (a.param x)) ∧
      ∀ p ∈ Tilt.strip 1 1 4 12 d r, Tilt.SmoothAt γ q v (fun x => a.S x-a.z) p := by
  obtain ⟨δ,η,K,κ,L,hδ,hη,hK,hκ,hL,hap⟩ := apriori hg hC hr
  obtain ⟨δ',η',hδ',hη',hsl⟩ := speed_limit hg hC hr
  obtain ⟨δ₀,hδ₀,hnear⟩ := strength_near hg
  refine ⟨min δ (min δ' δ₀),min η (min η' (1/4)),
    lt_min hδ (lt_min hδ' hδ₀),lt_min hη (lt_min hη' (by norm_num)),?_⟩
  intro n j c b D G a h he hn hc hc' hc₀ hb hb' hu hs d r
  obtain ⟨h₁,h₂,h₃⟩ := show b ≤ η ∧ b ≤ η' ∧ b ≤ 1/4 by
    simpa only [le_min_iff] using hb'
  have hl := mul_le_mul_of_nonneg_right (min_le_left δ (min δ' δ₀)) hb.le
  have hl' := mul_le_mul_of_nonneg_right (min_le_right δ (min δ' δ₀)) hb.le
  have hl₂ := hl'.trans (mul_le_mul_of_nonneg_right (min_le_left δ' δ₀) hb.le)
  have hl₃ := hl'.trans (mul_le_mul_of_nonneg_right (min_le_right δ' δ₀) hb.le)
  obtain ⟨e,heq,htgt,hreg,hstr,hv,hit,hleft,hright,hi,J,hJ,hconf⟩ :=
    hap h he hn hc hc' hc₀ hb h₁ (hu.trans hl) (hs.trans hl)
  let V := fun x => tiltMap hg (a.param x)
  have hreg' (y) (hy : y ∈ e.target) :=
    And.intro (hreg y hy).1 (hreg y hy).2.1
  have hrec (x) : e.symm (V x) = postMap hg (a.param x) := (hi x).2.2.1
  have hρ : 0 < κ*b^2 := by positivity
  have hstep : local_step γ b d r (κ*b^2) e.symm V := by
    apply hlocal γ hg b hb h₃ e V _ hρ heq htgt hreg' hstr hv hit hleft hright
    intro x
    refine ⟨(hi x).2.1,?_⟩
    rw [hrec]
    obtain ⟨hq,hS⟩ := h.bounds he hn hr x
    exact post_gap hg hb h₃ (hnear hb h₃ (hq.trans (hu.trans hl₃))
      (hS.trans (hs.trans hl₃))).2
  have hbound (T : ℝ) (hT : 4 < T) (Y : Tilt.Plane → State)
      (hY : evolves γ d r T e.symm V Y) :
      ∀ w ∈ wedge T d r, Y w ∈ e.target ∧ ‖fderiv ℝ Y w‖ ≤ J ∧
        Y w ∈ closedBall (V (-1/4)) (κ*b^2/2) := by
    have hy : ContinuousOn Y (wedge T d r) :=
      fun z hz => (hY.2 z hz).1.continuousAt.continuousWithinAt
    intro w hw
    obtain ⟨hm,hj⟩ := hconf (T := T) (Y := Y) hT hY.1 hy
      (fun z hz _ => hY.2 z hz) w hw
    exact ⟨htgt (closedBall_subset_closedBall (half_le_self hρ.le) hm),hj,hm⟩
  have hh := reach_wedge hstep hJ
  suffices ∃ Y, evolves γ d r 12 e.symm V Y by
    obtain ⟨Y,hY⟩ := this
    have hm := hbound 12 (by norm_num) Y hY
    obtain ⟨ht,hs'⟩ := lift_strip (T := 12) (r := r) (Y := Y) hg h heq hreg' hrec hY.1
      (fun z hz => ⟨(hm z hz).1,hY.2 z hz⟩)
    let U := e.symm ∘ Y ∘ Tilt.shift d
    exact ⟨Tilt.logP γ U,Tilt.vel U,ht,fun p hp => (hs' p hp).1⟩
  apply hh
  intro T hT Y hY w hw
  have hm := hbound T hT Y hY
  exact ⟨(hm w hw).2.2,(hm w hw).2.1,
    hsl (G := G) (a := a) (T := T) (Y := Y) (e := e)
      h he hn hc hc' hb h₂ (hu.trans hl₂) (hs.trans hl₂)
      heq hreg' hrec hY.1 (fun z hz => ⟨(hm z hz).1,hY.2 z hz⟩) w hw⟩

end ForwardGrid
end Glass
