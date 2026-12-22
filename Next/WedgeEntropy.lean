import Next.LocalStep

open Set
namespace Glass.ForwardGrid

/-- Entropy on a vertical segment uses only the equation in the old closed wedge. -/
theorem wedge_entropy {γ b r T : ℝ} {e : OpenPartialHomeomorph State State}
    {V : ℝ → State} {Y : Tilt.Plane → State}
    (hg : 1 < γ) (he : ∀ x, e x = gammaFlux γ b x)
    (hr : ∀ y ∈ e.target, Physical γ (e.symm y) ∧ ContDiffAt ℝ 1 e.symm y)
    (ho : evolves γ (1/chi γ b) r T e.symm V Y)
    (ht : ∀ w ∈ wedge T (1/chi γ b) r, Y w ∈ e.target)
    (p : Tilt.Plane) (hp : p ∈ wedge T (1/chi γ b) r) :
    entropy γ (e.symm (Y p)) = entropy γ (e.symm (V p.2)) := by
  let d := 1/chi γ b
  let l := 4+d*(1-p.2)
  let U := e.symm ∘ Y ∘ Tilt.shift d
  have hseg (t : ℝ) (h : t ∈ Icc l (p.1+l)) : Tilt.SolvesAt γ U (p.2,t) := by
    have hm : Tilt.shift d (t,p.2) ∈ wedge T d r := by
      refine ⟨hp.1, sub_nonneg.mpr h.1, ?_⟩
      exact (sub_le_iff_le_add.mpr h.2).trans hp.2.2
    exact Tilt.pull_back (p := (p.2,t)) hg he hr (ht _ hm) (ho.2 _ hm)
  have h := Tilt.entropy_slice hg (U := U) (x := p.2)
    (show l ≤ p.1+l from le_add_of_nonneg_left hp.2.1) hseg
  simpa only [U, Function.comp_apply, Tilt.shift, l, add_sub_cancel_right, sub_self,
    Prod.mk.eta, ho.1] using h

end Glass.ForwardGrid
