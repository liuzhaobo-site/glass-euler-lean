import Next.TiltEuler
import Next.EulerRows
import Paper.Sections.RelativeFlux
import Paper.Sections.Charts

namespace Glass.Tilt

theorem AcousticAt.solves {γ : ℝ} {q v : Plane → ℝ} {S : ℝ → ℝ} {p : Plane}
    (he : AcousticAt γ q v S (p.2,p.1)) (hg : 1 < γ) (hq : ContDiffAt ℝ 1 q p)
    (hv : ContDiffAt ℝ 1 v p) (hs : ContDiffAt ℝ 1 S p.2) :
    SolvesAt γ (fun z => gasState γ (q z) (v z) (S z.2)) (p.2,p.1) := by
  let U : Plane → State := fun z => gasState γ (q z) (v z) (S z.2)
  have hc : ContDiffAt ℝ 1 U p := by
    have ht : ContDiffAt ℝ 1 (fun z : Plane =>
        triple (gasTau γ (q z) (S z.2)) (v z) (Real.exp (q z))) p := by
      apply (contDiffAt_piLp _).mpr
      intro i
      fin_cases i
      · exact (((hs.comp p contDiffAt_snd).sub hq).div_const γ).exp
      · exact hv
      · exact hq.exp
    exact ((conserved_smooth γ).of_le (by decide)).contDiffAt.comp p ht
  have hp : Physical γ (U p) := gasState_physical hg _ _ _
  refine ⟨hc,hp,?_⟩
  have hd := (hc.differentiableAt one_ne_zero).hasFDerivAt
  have ht := hd.comp_hasDerivAt (f := fun t => (t,p.2)) p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hx := ((flux_diff hp).hasFDerivAt.comp p hd).comp_hasDerivAt
    (f := fun y => (p.1,y)) p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  have h := he.euler hg
  change deriv (U ∘ fun t => (t,p.2)) p.1 +
    deriv ((flux γ ∘ U) ∘ fun y => (p.1,y)) p.2 = 0 at h
  rw [ht.deriv,hx.deriv] at h
  exact h

end Glass.Tilt

