import Next.TiltContinue

open Set Real Metric
namespace Glass.ForwardGrid

set_option maxHeartbeats 750000 in
/-- Retain the regularity of the velocity projection of the pulled-back
conserved state, including at points on the boundary of the strip. -/
theorem strip_classical {γ : ℝ} (hg : 1 < γ) {C R : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ R) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧
    ∀ {n j : ℕ} {c b D : ℝ} {G : ForwardGrid n c b} {a : G.Input},
    G.Ready R a → G.Estimates γ C D j → 0 < n → 0 < c → c ≤ 1 → 2*c ≤ beta γ/160 → 0 < b → b ≤ η →
    ‖G.u a.x 0‖ + C*c^5*b^7 ≤ δ*b →
    2*(R*b^6) + |G.out a.x 0 - (entropy γ (reference γ) + jump γ b)| ≤ δ*b →
    let d := 1/chi γ b
    let r := (1-b/64)/chi γ b
    ∃ q v : Tilt.Plane → ℝ,
      (∀ x, (q (4+d*(1-x),x),v (4+d*(1-x),x)) = outgoingPair hg (a.param x)) ∧
      ∀ p ∈ Tilt.strip 1 1 4 12 d r, Tilt.SmoothAt γ q v (fun x => a.S x-a.z) p ∧
        ContDiffAt ℝ 1 v (p.2,p.1) := by
  obtain ⟨δ,η,_,κ,_,hδ,hη,_,hκ,_,ha⟩ := apriori hg hC hr
  obtain ⟨δ',η',hδ',hη',hspeed⟩ := speed_limit hg hC hr
  obtain ⟨δ₀,hδ₀,hnear⟩ := strength_near hg
  refine ⟨min δ (min δ' δ₀), min η (min η' (1/4)),
    lt_min hδ (lt_min hδ' hδ₀), lt_min hη (lt_min hη' (by norm_num)), ?_⟩
  intro n j c b D G a h he hn hc hc' hc₀ hb hb' hu hs d r
  obtain ⟨h₁,h₂,h₃⟩ := show b ≤ η ∧ b ≤ η' ∧ b ≤ 1/4 by
    simpa only [le_min_iff] using hb'
  simp only [min_mul_of_nonneg _ _ hb.le,le_min_iff] at hu hs
  obtain ⟨e,heq,htgt,hreg,hstr,hv,hit,hleft,hright,hi,J,hJ,hconf⟩ :=
    ha h he hn hc hc' hc₀ hb h₁ hu.1 hs.1
  let V := fun x => tiltMap hg (a.param x)
  have hreg' (y) (hy : y ∈ e.target) := And.intro (hreg y hy).1 (hreg y hy).2.1
  have hrec (x) : e.symm (V x) = postMap hg (a.param x) := (hi x).2.2.1
  have hρ : 0 < κ*b^2 := by positivity
  have hstep := tilt_restart γ hg b hb h₃ e V _ hρ heq htgt hreg' hstr hv hit hleft hright
    (fun x => by
      refine ⟨(hi x).2.1,?_⟩
      rw [hrec]
      obtain ⟨hq,hS⟩ := h.bounds he hn hr x
      exact post_gap hg hb h₃ (hnear hb h₃ (hq.trans hu.2.2) (hS.trans hs.2.2)).2)
  have hfull {T : ℝ} {Y : Tilt.Plane → State} (hT : 4 < T)
      (hy : evolves γ d r T e.symm V Y) :=
    hconf (Y := Y) hT hy.1 (fun w hw => (hy.2 w hw).1.continuousAt.continuousWithinAt)
      (fun w hw _ => hy.2 w hw)
  have hsol {T : ℝ} {Y : Tilt.Plane → State} (hT : 4 < T)
      (hy : evolves γ d r T e.symm V Y) (w) (hw : w ∈ wedge T d r) :=
    And.intro (htgt (closedBall_subset_closedBall (half_le_self hρ.le)
      (hfull hT hy w hw).1)) (hy.2 w hw)
  obtain ⟨Y,hY⟩ := reach_wedge hstep hJ (fun T hT Y hy w hw =>
    ⟨(hfull hT hy w hw).1, (hfull hT hy w hw).2,
     hspeed (T := T) (Y := Y) (e := e) h he hn hc hc' hb h₂ hu.2.1 hs.2.1
       heq hreg' hrec hy.1 (hsol hT hy) w hw⟩)
  have H := hsol (T := 12) (by norm_num) hY
  obtain ⟨htrace,hstrip⟩ := lift_strip (Y := Y) (T := 12) (r := r) hg h heq hreg' hrec hY.1 H
  let U := e.symm ∘ Y ∘ Tilt.shift d
  refine ⟨Tilt.logP γ U,Tilt.vel U,htrace,fun p hp => ⟨(hstrip p hp).1,?_⟩⟩
  obtain ⟨hm,hy⟩ := H _ (in_wedge hp)
  have hu' : Tilt.SolvesAt γ U p := Tilt.pull_back hg heq hreg' hm hy
  exact (EuclideanSpace.proj 1 : State →L[ℝ] ℝ).contDiff.contDiffAt.comp (p.2,p.1) hu'.1

end Glass.ForwardGrid
