import Next.ShortFlow
import Next.SpaceLabels
import Next.PlaneInverse
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set
namespace Glass.Tilt

variable {A M h : ℝ} {X P : Labels} {F : Velocities}

theorem smoothFlow.space_diff (hs : smoothFlow h F X P) (i : Bool) {p : ℝ × ℝ}
    (ht : p.1 ∈ Ioo (-h) h) :
    ContDiffAt ℝ 1 (spaceMap X i) p ∧ ∀ v : ℝ × ℝ,
      fderiv ℝ (spaceMap X i) p v =
        (v.1,v.1 * (transported F X i p).1 + v.2 * (P i p).1) := by
  obtain ⟨hc,hd⟩ := hs i p ht
  refine ⟨contDiffAt_fst.prodMk hc.fst,?_⟩
  intro v
  have hD := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
    (hc.differentiableAt one_ne_zero).hasFDerivAt.fst
  change fderiv ℝ (fun q : ℝ × ℝ => (q.1,(pairFlow X i q).1)) p v = _
  rw [hD.fderiv]
  change (v.1,(fderiv ℝ (pairFlow X i) p v).1) = _
  rw [hd]
  rfl

theorem smoothFlow.label_diff (hs : smoothFlow h F X P) (hx : admissible M X)
    (hp : slopeBox M P) (i : Bool) {p : ℝ × ℝ} (ht : p.1 ∈ Ioo (-h) h) :
    ContDiffAt ℝ 1 (labelMap X i) (spaceMap X i p) := by
  obtain ⟨hc,hd⟩ := hs.space_diff i ht
  refine plane_inverse hc (hx.labelMap_spaceMap i) ?_
  intro u v he
  rw [hd,hd,Prod.mk.injEq] at he
  obtain ⟨ha,hb⟩ := he
  rw [ha] at hb
  have hn : (P i p).1 ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (hp i p).1.1).ne'
  exact Prod.ext ha (mul_right_cancel₀ hn (add_left_cancel hb))

theorem smoothFlow.profile_diff (hs : smoothFlow h F X P) (hx : admissible M X)
    (hp : slopeBox M P) (i : Bool) {q : ℝ × ℝ} (ht : q.1 ∈ Ioo (-h) h) :
    ContDiffAt ℝ 1 (profile X i) q := by
  have ht' : (labelMap X i q).1 ∈ Ioo (-h) h := ht
  have hc := hs.label_diff hx hp i ht'
  rw [hx.spaceMap_labelMap] at hc
  exact (hs i _ ht').1.snd.comp q hc

end Glass.Tilt

