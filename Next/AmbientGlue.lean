import Next.ExtendZeroLine
import Mathlib.Tactic.Abel

open Set Filter
open scoped Topology
namespace Glass.Tilt

/-- Glue below and above a graph. The matching data are only prescribed
over a closed interval, including its two endpoints. -/
theorem ambient_glue {F G : Plane → State} {B : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 G) (hb : ContDiff ℝ 1 B)
    (he : ∀ x ∈ Icc a b, F (B x,x) = G (B x,x) ∧
      fderiv ℝ F (B x,x) = fderiv ℝ G (B x,x)) :
    ∃ H : Plane → State, ContDiff ℝ 1 H ∧
      (∀ p : Plane, p.2 ∈ Icc a b → p.1 ≤ B p.2 → H p = F p) ∧
      (∀ p : Plane, B p.2 ≤ p.1 → H p = G p) ∧
      ∀ p : Plane, B p.2 < p.1 → H =ᶠ[𝓝 p] G := by
  let U := fun p : Plane => (p.1+B p.2,p.2)
  let V := fun p : Plane => (p.1-B p.2,p.2)
  have hu : ContDiff ℝ 1 U :=
    (contDiff_fst.add (hb.comp contDiff_snd)).prodMk contDiff_snd
  have hv : ContDiff ℝ 1 V :=
    (contDiff_fst.sub (hb.comp contDiff_snd)).prodMk contDiff_snd
  let D := (F ∘ U) - (G ∘ U)
  have hd : ContDiff ℝ 1 D := (hf.comp hu).sub (hg.comp hu)
  have hzero (x : ℝ) (hx : x ∈ Icc a b) :
      D (0,x) = 0 ∧ fderiv ℝ D (0,x) = 0 := by
    have h₀ : U (0,x) = (B x,x) := by simp [U]
    have hi := (hu.differentiable one_ne_zero (0,x)).hasFDerivAt
    have h₁ := (hf.differentiable one_ne_zero _).hasFDerivAt.comp (0,x) hi
    have h₂ := (hg.differentiable one_ne_zero _).hasFDerivAt.comp (0,x) hi
    constructor
    · simp only [D, Pi.sub_apply, Function.comp_apply, h₀, (he x hx).1, sub_self]
    · refine (h₁.sub h₂).fderiv.trans ?_
      rw [h₀,(he x hx).2,sub_self]
  obtain ⟨R,hr,hrd,hr₀⟩ := extend_zero_line hab hd hzero
  let W := fun p : Plane => if p.1 ≤ 0 then R p else (0 : State)
  have hw : ContDiff ℝ 1 W := by
    refine (join_half (g := fun _ => (0 : State)) hr contDiff_const continuous_fst ?_ ?_).1
    · rintro ⟨s,x⟩ (hs : s = 0)
      subst s
      exact (hr₀ x).1
    · rintro ⟨s,x⟩ (hs : s = 0)
      subst s
      rw [(hr₀ x).2, fderiv_const_apply]
  let H := G + (W ∘ V)
  have hright (p : Plane) (hp : B p.2 ≤ p.1) : H p = G p := by
    have hz : W (V p) = 0 := by
      unfold W V
      dsimp only
      rcases hp.eq_or_lt with h|h
      · rw [← h,sub_self,ite_eq_left le_rfl]
        exact (hr₀ p.2).1
      · exact ite_eq_right (not_le.mpr (sub_pos.mpr h))
    simp only [H,Pi.add_apply,Function.comp_apply,hz,add_zero]
  refine ⟨H,hg.add (hw.comp hv),?_,hright,?_⟩
  · intro p hx hp
    have h₁ : W (V p) = R (V p) := ite_eq_left (sub_nonpos.mpr hp)
    have h₂ : U (V p) = p := by simp [U,V]
    simp only [H,Pi.add_apply,Function.comp_apply,h₁,hrd (V p) hx,D,Pi.sub_apply,h₂]
    abel
  · intro p hp
    have h : Continuous (fun q : Plane => B q.2) := hb.continuous.comp continuous_snd
    filter_upwards [(isOpen_lt h continuous_fst).mem_nhds hp] with q hq
    exact hright q (le_of_lt hq)

end Glass.Tilt
