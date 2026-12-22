import Next.RecoverSound
import Next.RecoverInvariant
import Next.TiltDeviation

open Real
namespace Glass.Tilt

variable {γ : ℝ} {S : ℝ → ℝ} {q v : Plane → ℝ} {p : Plane}

def RIAt (γ : ℝ) (q v : Plane → ℝ) (S : ℝ → ℝ) (p : Plane) (ε : ℝ) : Prop :=
  let c := acousticC γ (q p) (S p.2)
  HasDerivAt (fun y => zInvariant γ ε (q (p.1+ε/c*(y-p.2),y))
    (v (p.1+ε/c*(y-p.2),y)) (S y))
    (beta γ*deriv S p.2/2*(zInvariant γ ε (q p) (v p) (S p.2) -
      zInvariant γ (-ε) (q p) (v p) (S p.2))) p.2

private theorem along {u : ℝ} {f : Plane → ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun y => f (p.1+u*(y-p.2),y))
      (deriv (fun y => f (p.1,y)) p.2 + u*deriv (fun t => f (t,p.2)) p.1) p.2 := by
  have ha : HasDerivAt (fun y => p.1+u*(y-p.2)) u p.2 := by
    simpa only [mul_one] using (((hasDerivAt_id' p.2).sub_const p.2).const_mul u).const_add p.1
  let g := fun y => (p.1+u*(y-p.2),y)
  have he : g p.2 = p := by simp [g]
  have hg : HasDerivAt g (u,1) p.2 := ha.prodMk (hasDerivAt_id' p.2)
  have hf' : DifferentiableAt ℝ f (g p.2) := by rwa [he]
  have hd := hf'.hasFDerivAt.comp_hasDerivAt p.2 hg
  have hx := hf.hasFDerivAt.comp_hasDerivAt (f := fun y => (p.1,y)) p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  have ht := hf.hasFDerivAt.comp_hasDerivAt (f := fun t => (t,p.2)) p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  rw [he,show ((u,1) : Plane) = ((0,1) : Plane) + u • ((1,0) : Plane) by ext <;> simp,
    map_add,map_smul,smul_eq_mul] at hd
  simp only [Function.comp_def] at hx ht
  rw [hx.deriv,ht.deriv]
  exact hd

theorem acoustic_of_invariants (hg : 1 < γ)
    (hq : DifferentiableAt ℝ q p) (hv : DifferentiableAt ℝ v p)
    (hs : DifferentiableAt ℝ S p.2)
    (hz : ∀ i, RIAt γ q v S p (orientation i)) :
    AcousticAt γ q v S (p.2,p.1) := by
  let c := acousticC γ (q p) (S p.2)
  have hc : 0 < c := acousticC_pos hg _ _
  have ht := hq.hasFDerivAt.comp_hasDerivAt (f := fun t => (t,p.2)) p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hx := hq.hasFDerivAt.comp_hasDerivAt (f := fun y => (p.1,y)) p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  simp only [Function.comp_def] at hx ht
  have hh (i : Bool) :
      let ε := orientation i
      deriv (fun y => v (p.1,y)) p.2 + ε/c*deriv (fun t => v (t,p.2)) p.1 +
      ε*(deriv (fun y => exp (q (p.1,y))) p.2 +
        ε/c*deriv (fun t => exp (q (t,p.2))) p.1)/c = 0 := by
    let ε := orientation i
    let g := fun y : ℝ => (p.1+ε/c*(y-p.2),y)
    have hgp : g p.2 = p := by simp [g]
    have hz' : HasDerivAt (fun y => zInvariant γ ε (q (g y)) (v (g y)) (S y))
        (beta γ*deriv S p.2/2*(zInvariant γ ε (q (g p.2)) (v (g p.2)) (S p.2) -
          zInvariant γ (-ε) (q (g p.2)) (v (g p.2)) (S p.2))) p.2 := by
      rw [hgp]
      exact hz i
    have hc' := recover_invariant (ε := ε) (q := q ∘ g) (v := v ∘ g) hg
      (along (u := ε/c) hq) (along (u := ε/c) hv) hs.hasDerivAt hz'
    simp only [Function.comp_apply,hgp] at hc'
    dsimp only
    rw [hx.exp.deriv,ht.exp.deriv]
    rw [hx.deriv,ht.deriv] at hc'
    dsimp only [ε,c] at hc' ⊢
    linear_combination hc'
  exact ⟨hq,hv,hs,recover_sound hc (hh true) (hh false)⟩

end Glass.Tilt

