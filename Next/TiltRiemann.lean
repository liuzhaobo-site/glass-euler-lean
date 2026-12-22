import Paper.Sections.Reset
import Next.TraceTime

/-! §6.2, p. 9. With material position as parameter the two invariant
equations contain only the spatial entropy derivative. -/
open Real
namespace Glass

variable {γ ε x c : ℝ}

theorem tilt_cancel {Px Pt vx vt : ℝ} (hc : 0 < c) (hε : ε = -1 ∨ ε = 1)
    (hPx : Px = -vt) (hvx : vx = -Pt/c^2) :
    (vx + ε/c*vt) + ε*(Px + ε/c*Pt)/c = 0 := by
  rw [hvx,hPx]
  rcases hε with rfl | rfl <;> field_simp <;> ring

theorem tilt_riemann (hg : 1 < γ) {q v S : ℝ → ℝ} {q' v' S' : ℝ}
    (hq : HasDerivAt q q' x) (hv : HasDerivAt v v' x) (hS : HasDerivAt S S' x)
    (hcancel : v' + ε*exp (q x)*q'/acousticC γ (q x) (S x) = 0) :
    HasDerivAt (fun y => zInvariant γ ε (q y) (v y) (S y))
      (beta γ*S'/2*(zInvariant γ ε (q x) (v x) (S x) -
        zInvariant γ (-ε) (q x) (v x) (S x))) x := by
  have hgap : HasDerivAt (fun y => zGap γ (q y) (S y))
      (exp (q x)*q'/acousticC γ (q x) (S x) + beta γ*S'*zGap γ (q x) (S x)) x := by
    have ha := (alpha_bounds hg).1
    have hγ := zero_lt_one.trans hg
    rw [mul_div_right_comm,pressure_div_c hg]
    unfold zGap gasH
    convert (((hq.const_mul (alpha γ)).add (hS.const_mul (beta γ))).exp.div_const
      (√γ * alpha γ)) using 1
    simp only [Pi.add_apply]
    field_simp
  simp_rw [zInvariant_eq hg]
  convert hv.add (hgap.const_mul ε) using 1
  linear_combination -hcancel

private theorem tilt_along {Γ : ℝ → ℝ} {u : ℝ} (hΓ : HasDerivAt Γ u x)
    {f : ℝ × ℝ → ℝ} (hf : DifferentiableAt ℝ f (Γ x,x)) :
    deriv (fun y => f (Γ y,y)) x = deriv (fun y => f (Γ x,y)) x +
      u * deriv (fun t => f (t,x)) (Γ x) := by
  have ht : HasDerivAt Γ (-1/(-u⁻¹)) x := by simpa using hΓ
  rw [trace_derivative ht hf,div_neg,div_inv_eq_mul,sub_neg_eq_add,mul_comm]

/-- Both pressure equations are in the original coordinates (time, position).
The only hypothesis on the characteristic is its tangent at the point. -/
theorem tilt_riemann_physical (hg : 1 < γ) (hε : ε = -1 ∨ ε = 1)
    {Γ S : ℝ → ℝ} {q v : ℝ × ℝ → ℝ} {S' : ℝ}
    (hc : c = acousticC γ (q (Γ x,x)) (S x))
    (hΓ : HasDerivAt Γ (ε/c) x)
    (hq : DifferentiableAt ℝ q (Γ x,x)) (hv : DifferentiableAt ℝ v (Γ x,x))
    (hS : HasDerivAt S S' x)
    (hPx : deriv (fun y => exp (q (Γ x,y))) x = -deriv (fun t => v (t,x)) (Γ x))
    (hvx : deriv (fun y => v (Γ x,y)) x = -deriv (fun t => exp (q (t,x))) (Γ x)/c^2) :
    HasDerivAt (fun y => zInvariant γ ε (q (Γ y,y)) (v (Γ y,y)) (S y))
      (beta γ*S'/2*(zInvariant γ ε (q (Γ x,x)) (v (Γ x,x)) (S x) -
        zInvariant γ (-ε) (q (Γ x,x)) (v (Γ x,x)) (S x))) x := by
  have hpath := hΓ.prodMk (hasDerivAt_id' x)
  have hq' : DifferentiableAt ℝ (fun y => q (Γ y,y)) x :=
    (hq.hasFDerivAt.comp_hasDerivAt (f := fun y => (Γ y,y)) x hpath).differentiableAt
  have hv' : DifferentiableAt ℝ (fun y => v (Γ y,y)) x :=
    (hv.hasFDerivAt.comp_hasDerivAt (f := fun y => (Γ y,y)) x hpath).differentiableAt
  have hp : DifferentiableAt ℝ (fun z => exp (q z)) (Γ x,x) := hq.exp
  refine tilt_riemann hg hq'.hasDerivAt hv'.hasDerivAt hS ?_
  rw [← hc,mul_assoc,← hq'.hasDerivAt.exp.deriv,tilt_along hΓ hp,tilt_along hΓ hv]
  exact tilt_cancel (hc.trans_gt (acousticC_pos hg _ _)) hε hPx hvx

end Glass
