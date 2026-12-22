import Next.TiltEntropy
import Next.EulerAcoustic
import Next.TiltPull
import Next.TiltData

open Real Set
namespace Glass.ForwardGrid
variable {γ c b R T r : ℝ} {n : ℕ} {G : ForwardGrid n c b} {a : G.Input}

def wedge (T d r : ℝ) : Set Tilt.Plane :=
  {w | w.2 ≤ 1 ∧ w.1 ∈ Icc 0 (T-4-(d-r)*(1-w.2))}

theorem in_wedge {d : ℝ} {p : Tilt.Plane} (hp : p ∈ Tilt.strip 1 1 4 T d r) :
    Tilt.shift d (p.2,p.1) ∈ wedge T d r := by
  refine ⟨hp.1,?_,?_⟩ <;> simp only [Tilt.shift] <;> linarith only [hp.2.1,hp.2.2]

theorem lift_strip (hg : 1 < γ) (h : G.Ready R a)
    {e : OpenPartialHomeomorph State State} (he : ∀ x, e x = gammaFlux γ b x)
    (hr : ∀ y ∈ e.target, Physical γ (e.symm y) ∧ ContDiffAt ℝ 1 e.symm y)
    (hi : ∀ x, e.symm (tiltMap hg (a.param x)) = postMap hg (a.param x))
    {Y : Tilt.Plane → State} (hy : ∀ x, Y (0,x) = tiltMap hg (a.param x))
    (hz : ∀ w ∈ wedge T (1/chi γ b) r, Y w ∈ e.target ∧ Tilt.TiltedAt γ e.symm Y w) :
    let d := 1/chi γ b
    let U := e.symm ∘ Y ∘ Tilt.shift d
    let q := Tilt.logP γ U
    let v := Tilt.vel U
    let S := fun x => a.S x-a.z
    (∀ x, (q (4+d*(1-x),x),v (4+d*(1-x),x)) = outgoingPair hg (a.param x)) ∧
    ∀ p ∈ Tilt.strip 1 1 4 T d r,
      Tilt.SmoothAt γ q v S p ∧ entropy γ (U (p.2,p.1)) = S p.1 ∧
      gammaFlux γ b (gasState γ (q (p.2,p.1)) (v (p.2,p.1)) (S p.1)) =
        Y (Tilt.shift d (p.2,p.1)) := by
  intro d U q v S
  have hu (x : ℝ) : U (4+d*(1-x),x) = postMap hg (a.param x) := by
    simp only [U, Function.comp_apply, Tilt.shift, sub_self, hy, hi]
  have hsol (p) (hp : p ∈ Tilt.strip 1 1 4 T d r) : Tilt.SolvesAt γ U p := by
    obtain ⟨hm,hY⟩ := hz _ (in_wedge hp)
    exact Tilt.pull_back hg he hr hm hY
  constructor
  · intro x
    unfold q v Tilt.logP Tilt.vel
    rw [hu,postMap,transmittedState,gasState_pressure hg,log_exp]
    rfl
  intro p hp
  have hseg : entropy γ (U (p.2,p.1)) = S p.1 := by
    have hl : 4+d*(1-p.1) ≤ p.2 := by linarith only [hp.2.1]
    rw [Tilt.entropy_slice hg hl (U := U) (x := p.1) (by
      intro y hY
      exact hsol _ ⟨hp.1,by dsimp; linarith only [hY.1],hY.2.trans hp.2.2⟩),
      hu, postMap, transmittedState, gasState_entropy hg]
    rfl
  have hS : ContDiffAt ℝ 1 S p.1 :=
    (h.2.1.contDiffAt.of_le (by decide)).sub contDiffAt_const
  refine ⟨(hsol p hp).acoustic hg hS hseg,hseg,?_⟩
  rw [← hseg, show gasState γ (q (p.2,p.1)) (v (p.2,p.1)) (entropy γ (U (p.2,p.1))) =
    U (p.2,p.1) from gasState_surj hg (hsol p hp).2.1, ← he]
  exact e.right_inv (hz _ (in_wedge hp)).1

end Glass.ForwardGrid
