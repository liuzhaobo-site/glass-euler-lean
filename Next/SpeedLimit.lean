import Next.BallData
import Next.ExitSpeed
import Next.CompactSound

open Real Set Metric
namespace Glass.ForwardGrid
variable {γ : ℝ}

theorem speed_limit (hg : 1 < γ) {C R : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ R) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∀ {n j : ℕ} {b c D : ℝ}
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
    ∀ w ∈ wedge T d r,
      let c' := EulerSound γ (e.symm (Y w))
      ∀ s : ℝ, s = -c' ∨ s = 0 ∨ s = c' →
        0 ≤ s/(1+s/chi γ b) ∧ (d-r)*(s/(1+s/chi γ b)) < 1/2 := by
  obtain ⟨δ,η,hδ,hη,hsp⟩ := speed_from_data hg hC hr
  refine ⟨δ,min η (1/4),hδ,lt_min hη (by norm_num),?_⟩
  intro n j b c D G a h he hn hc hc' hb hb' hu hs d r T e heq hreg hi Y hY hsol w hw
  obtain ⟨hη',hb₀⟩ := le_min_iff.mp hb'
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
  have hdist := hsp (G := G) (a := a) (T := T) (q := q) (v := v)
    h he hn hc hc' hb hη' hu hs hr' hmid hrd hline
    (fun z hz => (hstrip z hz).1) p hp
  have hspeed : EulerSound γ (U (p.2,p.1)) = Tilt.sound γ q (fun x => a.S x-a.z) p := by
    rw [eulerSound_eq_acoustic hg (show Physical γ (U (p.2,p.1)) from
      (hreg _ (hsol _ hw).1).1)]
    rw [show entropy γ (U (p.2,p.1)) = a.S p.1-a.z from (hstrip p hp).2.1]
    rfl
  have hc₀ : 0 < EulerSound γ (U (p.2,p.1)) := by
    rw [hspeed]
    exact acousticC_pos hg _ _
  rw [← hspeed] at hdist
  exact (exit_speed hg hb hc₀ hdist).2.2

end Glass.ForwardGrid
