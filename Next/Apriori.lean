import Next.BallData
import Next.PhysicalBounds
import Next.JacobianBound

open Real Set Metric
open scoped ContDiff
namespace Glass.ForwardGrid
variable {γ : ℝ}

set_option maxHeartbeats 700000 in
theorem apriori (hg : 1 < γ) {C R : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ R) :
    ∃ δ η K κ L : ℝ, 0 < δ ∧ 0 < η ∧ 0 < K ∧ 0 < κ ∧ 0 < L ∧
    ∀ {n j : ℕ} {c b D : ℝ} {G : ForwardGrid n c b} {a : G.Input},
    G.Ready R a → G.Estimates γ C D j → 0 < n → 0 < c → c ≤ 1 → 2*c ≤ beta γ/160 → 0 < b → b ≤ η →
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
      ∃ J : ℝ, 0 < J ∧ ∀ {T : ℝ} {Y : Tilt.Plane → State}, 4 < T → (∀ x, Y (0,x) = V x) →
      ContinuousOn Y (wedge T (1/chi γ b) ((1-b/64)/chi γ b)) →
      (∀ w ∈ wedge T (1/chi γ b) ((1-b/64)/chi γ b),
        Y w ∈ ball (V (-1/4)) (κ*b^2) → Tilt.TiltedAt γ e.symm Y w) →
      ∀ w ∈ wedge T (1/chi γ b) ((1-b/64)/chi γ b),
        Y w ∈ closedBall (V (-1/4)) (κ*b^2/2) ∧ ‖fderiv ℝ Y w‖ ≤ J := by
  obtain ⟨δ,η,K,κ,L,hδ,hη,hK,hκ,hL,hball⟩ := ball_data hg hC hr
  obtain ⟨δ',η',hδ',hη',hphys⟩ := physical_bounds hg hC hr
  refine ⟨min δ δ',min η (min η' (1/4)),K,κ,L,lt_min hδ hδ',
    lt_min hη (lt_min hη' (by norm_num)),hK,hκ,hL,?_⟩
  intro n j c b D G a h he hn hc hc' hc₀ hb hb' hu hs U V
  obtain ⟨h₁,h₂,h₃⟩ := show b ≤ η ∧ b ≤ η' ∧ b ≤ 1/4 by
    simpa only [le_min_iff] using hb'
  have hl := mul_le_mul_of_nonneg_right (min_le_left δ δ') hb.le
  have hl' := mul_le_mul_of_nonneg_right (min_le_right δ δ') hb.le
  obtain ⟨e,heq,htgt,hreg,hstr,hv,hit,hleft,hright,hi,hconf⟩ :=
    hball h he hn hc hc' hb h₁ (hu.trans hl) (hs.trans hl)
  obtain ⟨B,hB,hS,hbound⟩ := hphys h he hn hc hc' hc₀ hb h₂ (hu.trans hl') (hs.trans hl')
  let d := 1/chi γ b
  let r := (1-b/64)/chi γ b
  have hd : r < d := (speed_window hg hb h₃).2.2
  have hA : 0 < 2*B/(d-r) := div_pos (by positivity) (sub_pos.mpr hd)
  let C₀ := closedBall (V (-1/4)) (κ*b^2)
  have hK₀ : IsCompact (e.symm '' C₀) :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.symm.continuousOn.mono htgt)
  have hP : ∀ u ∈ e.symm '' C₀, Physical γ u := by
    rintro _ ⟨y,hy,rfl⟩
    exact (hreg y (htgt hy)).1
  obtain ⟨J,hJ,hjac⟩ := jacobian_bound hg b d hA hB hK₀ hP
  refine ⟨e,heq,htgt,hreg,hstr,hv,hit,hleft,hright,hi,J,hJ,?_⟩
  intro T Y hT hY hcY hsol
  have hmem := hconf (T := T) (Y := Y) hY hcY hsol
  have hsub (w) (hw : w ∈ wedge T d r) : Y w ∈ ball (V (-1/4)) (κ*b^2) :=
    closedBall_subset_ball (half_lt_self (by positivity)) (hmem w hw)
  have ht (w) (hw : w ∈ wedge T d r) : Y w ∈ e.target ∧ Tilt.TiltedAt γ e.symm Y w :=
    ⟨htgt (ball_subset_closedBall (hsub w hw)),hsol w hw (hsub w hw)⟩
  obtain ⟨hline,hstrip⟩ := lift_strip hg h heq (fun y hy => ⟨(hreg y hy).1,(hreg y hy).2.1⟩) (fun x => (hi x).2.2.1) hY ht
  let W := e.symm ∘ Y ∘ Tilt.shift d
  let S := fun x => a.S x-a.z
  have hh := hbound (T := T) (q := Tilt.logP γ W) (v := Tilt.vel W) hline
    (fun p hp => (hstrip p hp).1)
  intro w hw
  refine ⟨hmem w hw,hjac (U := W) (Y := Y) (S := S) (T := T) hT hd hS
    (fun z hz => (ht z hz).2.1.differentiableAt one_ne_zero) ?_ w hw⟩
  intro p hp
  obtain ⟨ha,hent,hflux⟩ := hstrip p hp
  exact ⟨⟨Y (Tilt.shift d (p.2,p.1)),ball_subset_closedBall (hsub _ (in_wedge hp)),rfl⟩,
    hent,ha.1,(hh p hp).1,hflux⟩

end Glass.ForwardGrid
