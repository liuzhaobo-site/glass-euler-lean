import Next.TiltDirections
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! First equality in (6.11). Time is the first coordinate.
The acoustic system must hold in a neighbourhood, not only at the point. -/
noncomputable section
open Set Filter Real
open scoped Topology
namespace Glass.GradLaw12

abbrev Space := ℝ × ℝ
abbrev Field := Space → ℝ
abbrev et : Space := (1,0)
abbrev ex : Space := (0,1)
def D (a : Space) (f : Field) (p : Space) := fderiv ℝ f p a
def g (P v l : Field) : Field := fun p => -D et v p - l p * D et P p

variable {p : Space} {f h P v l : Field}

theorem dtime (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t => f (t,p.2)) (D et f p) p.1 :=
  hf.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))

theorem dspace (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun x => f (p.1,x)) (D ex f p) p.2 :=
  hf.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))

theorem dmul (a : Space) (hf : DifferentiableAt ℝ f p) (hh : DifferentiableAt ℝ h p) :
    D a (fun y => f y * h y) p = f p * D a h p + h p * D a f p := by
  simp [D, fderiv_fun_mul hf hh]

theorem dneg (a : Space) (f : Field) : D a (fun y => -f y) p = -D a f p := by
  simp [D, fderiv_fun_neg]

theorem dsub (a : Space) (hf : DifferentiableAt ℝ f p) (hh : DifferentiableAt ℝ h p) :
    D a (fun y => f y - h y) p = D a f p - D a h p := by
  simp [D, fderiv_fun_sub hf hh]

theorem d2 (a : Space) (hf : ContDiffAt ℝ 2 f p) :
    DifferentiableAt ℝ (D a f) p ∧
      ∀ b, D b (D a f) p = fderiv ℝ (fderiv ℝ f) p b a := by
  have H : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have ha := H.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) a p)
  refine ⟨ha.differentiableAt,fun b => ?_⟩
  unfold D
  rw [ha.fderiv]
  simp

theorem commute (hf : ContDiffAt ℝ 2 f p) : D ex (D et f) p = D et (D ex f) p := by
  rw [(d2 et hf).2,(d2 ex hf).2]
  exact hf.isSymmSndFDerivAt (by simp) ex et

theorem dg (a : Space) (hP : ContDiffAt ℝ 2 P p) (hv : ContDiffAt ℝ 2 v p)
    (hl : DifferentiableAt ℝ l p) :
    D a (g P v l) p = -D a (D et v) p -
      (l p * D a (D et P) p + D et P p * D a l p) := by
  unfold g
  rw [dsub a (f := fun z => -D et v z) (h := fun z => l z * D et P z) (d2 et hv).1.neg (hl.mul (d2 et hP).1),dneg,dmul a hl (d2 et hP).1]

theorem law (hP : ContDiffAt ℝ 2 P p) (hv : ContDiffAt ℝ 2 v p)
    (hl : DifferentiableAt ℝ l p)
    (h₁ : ∀ᶠ z in 𝓝 p, D ex P z = -D et v z)
    (h₂ : ∀ᶠ z in 𝓝 p, D ex v z = -(l z * l z * D et P z)) :
    D ex (g P v l) p + l p * D et (g P v l) p =
      (l p * D et l p - D ex l p) * D et P p := by
  have h₃ : D et (D ex P) p = D et (fun z => -D et v z) p :=
    congrArg (fun A : Space →L[ℝ] ℝ => A et)
      (Filter.EventuallyEq.fderiv_eq (show D ex P =ᶠ[𝓝 p] _ from h₁))
  have h₄ : D et (D ex v) p = D et (fun z => -(l z * l z * D et P z)) p :=
    congrArg (fun A : Space →L[ℝ] ℝ => A et)
      (Filter.EventuallyEq.fderiv_eq (show D ex v =ᶠ[𝓝 p] _ from h₂))
  rw [dneg] at h₃
  rw [dneg,dmul et (f := fun z => l z*l z) (hl.mul hl) (d2 et hP).1,dmul et hl hl] at h₄
  rw [dg ex hP hv hl,dg et hP hv hl,commute hv,commute hP,h₃,h₄]
  ring

end Glass.GradLaw12
