import Paper.Sections.Inverse
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! §6.2, p. 9. The incoming sign for the time derivatives on the
tilted trace, and its spatial consequence wherever both signs persist. -/

open Real
namespace Glass

variable {s c Px vx Pt vt P' v' ε : ℝ}

theorem trace_time_sign (hs : 0 < s) (hsc : s < c)
    (hP : P' = Px - Pt/s) (hv : v' = vx - vt/s)
    (hPx : Px = -vt) (hvx : vx = -Pt/c^2)
    (hsign : |P'|/c ≤ v') (hε : ε = -1 ∨ ε = 1) :
    (-1/s - ε/c) * (vt + ε*Pt/c) = v' + ε*P'/c ∧
      0 ≤ v' + ε*P'/c ∧ vt + ε*Pt/c ≤ 0 := by
  have hc := hs.trans hsc
  have he : (-1/s - ε/c) * (vt + ε*Pt/c) = v' + ε*P'/c := by
    rw [hP,hv,hPx,hvx]
    rcases hε with rfl | rfl <;> field_simp <;> ring
  have ht : |P'/c| ≤ v' := by rwa [abs_div,abs_of_pos hc]
  have hp : 0 ≤ v' + ε*P'/c := by
    rcases hε with rfl | rfl
    · rw [neg_one_mul,neg_div]
      linarith only [(abs_le.mp ht).2]
    · rw [one_mul]
      linarith only [(abs_le.mp ht).1]
  have ha : -1/s - ε/c < 0 := by
    have hlt := one_div_lt_one_div_of_lt hs hsc
    rcases hε with rfl | rfl
    · rw [neg_div,neg_div]
      linarith
    · rw [neg_div]
      linarith [one_div_pos.mpr hc]
  refine ⟨he,hp,?_⟩
  by_contra! h
  exact (mul_neg_of_neg_of_pos ha h).not_ge (he.symm ▸ hp)

theorem space_pressure_bound (hc : 0 < c) (hPx : Px = -vt) (hvx : vx = -Pt/c^2)
    (hplus : vt + Pt/c ≤ 0) (hminus : vt - Pt/c ≤ 0) : c * |vx| ≤ Px := by
  have he : c * |vx| = |Pt/c| := by
    rw [hvx,abs_div,abs_neg,abs_of_pos (pow_pos hc 2),abs_div,abs_of_pos hc]
    field_simp
  rw [he,hPx,abs_le]
  constructor <;> linarith

variable {Γ : ℝ → ℝ} {x : ℝ}

/-- Coordinates are ordered as physical time and material position. -/
theorem trace_derivative (hΓ : HasDerivAt Γ (-1/s) x) {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (Γ x,x)) :
    deriv (fun y => f (Γ y,y)) x = deriv (fun y => f (Γ x,y)) x -
      deriv (fun t => f (t,x)) (Γ x) / s := by
  let D := fderiv ℝ f (Γ x,x)
  have ha : HasDerivAt (fun y => f (Γ y,y)) (D (-1/s,1)) x :=
    hf.hasFDerivAt.comp_hasDerivAt (f := fun y => (Γ y,y)) x (hΓ.prodMk (hasDerivAt_id' x))
  have hb : HasDerivAt (fun y => f (Γ x,y)) (D (0,1)) x :=
    hf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x (Γ x)).prodMk (hasDerivAt_id' x))
  have hc : HasDerivAt (fun t => f (t,x)) (D (1,0)) (Γ x) :=
    hf.hasFDerivAt.comp_hasDerivAt (Γ x) ((hasDerivAt_id' (Γ x)).prodMk (hasDerivAt_const (Γ x) x))
  have he : (-1/s,(1:ℝ)) = ((0:ℝ),(1:ℝ)) + (-1/s) • ((1:ℝ),(0:ℝ)) := by
    ext <;> simp
  rw [ha.deriv,hb.deriv,hc.deriv,he,map_add,map_smul,smul_eq_mul]
  ring

/-- Apply the trace formula to the actual gas invariants. Entropy is
constant in time at fixed material position. -/
theorem trace_time_invariant {γ S : ℝ} (hg : 1 < γ) (hs : 0 < s)
    (hΓ : HasDerivAt Γ (-1/s) x) {q v : ℝ × ℝ → ℝ}
    (hq : DifferentiableAt ℝ q (Γ x,x)) (hv : DifferentiableAt ℝ v (Γ x,x))
    (hc : c = acousticC γ (q (Γ x,x)) S) (hsc : s < c)
    (hPx : deriv (fun y => exp (q (Γ x,y))) x = -deriv (fun t => v (t,x)) (Γ x))
    (hvx : deriv (fun y => v (Γ x,y)) x = -deriv (fun t => exp (q (t,x))) (Γ x)/c^2)
    (hsign : |deriv (fun y => exp (q (Γ y,y))) x|/c ≤ deriv (fun y => v (Γ y,y)) x)
    (hε : ε = -1 ∨ ε = 1) :
    let W := deriv (fun t => zInvariant γ ε (q (t,x)) (v (t,x)) S) (Γ x)
    (-1/s - ε/c) * W = deriv (fun y => v (Γ y,y)) x +
      ε * deriv (fun y => exp (q (Γ y,y))) x / c ∧ W ≤ 0 := by
  have ht := (hasDerivAt_id' (Γ x)).prodMk (hasDerivAt_const (Γ x) x)
  have hq' : HasDerivAt (fun t => q (t,x)) (fderiv ℝ q (Γ x,x) (1,0)) (Γ x) :=
    hq.hasFDerivAt.comp_hasDerivAt (Γ x) ht
  have hv' : HasDerivAt (fun t => v (t,x)) (fderiv ℝ v (Γ x,x) (1,0)) (Γ x) :=
    hv.hasFDerivAt.comp_hasDerivAt (Γ x) ht
  have hp : DifferentiableAt ℝ (fun z => exp (q z)) (Γ x,x) := hq.exp
  have he := trace_time_sign hs hsc (trace_derivative hΓ hp) (trace_derivative hΓ hv)
    hPx hvx hsign hε
  intro W
  have hw : W = deriv (fun t => v (t,x)) (Γ x) +
      ε * deriv (fun t => exp (q (t,x))) (Γ x) / c := by
    unfold W
    rw [(zInvariant_deriv hg hq' hv' ε S).deriv,hv'.deriv,hc,mul_div_assoc]
  rw [hw]
  exact ⟨he.1,he.2.2⟩

end Glass
