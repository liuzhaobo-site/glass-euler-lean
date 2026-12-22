import Next.JoinHalf
import Next.TiltMaximum
import Paper.Defs.Euler
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open Set
namespace Glass.Tilt

/- A smooth bounded reflection about c. Its slope at c is exactly -1. -/
private def bend (l u : ℝ) : ℝ := u * (l^2 / (l^2 + u^2))

private def turn (l c x : ℝ) : ℝ := c + bend l (c-x)

variable {l a b : ℝ} {D : Plane → State}

private theorem bend_mem (hl : 0 < l) {u : ℝ} (hu : 0 ≤ u) :
    bend l u ∈ Icc 0 l := by
  unfold bend
  refine ⟨by positivity, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < l^2 + u^2)]
  have h : u*l ≤ l^2 + u^2 := by nlinarith [sq_nonneg (l-u)]
  linarith only [mul_le_mul_of_nonneg_left h hl.le]

private theorem turn_smooth (hl : 0 < l) (c : ℝ) : ContDiff ℝ 1 (turn l c) := by
  unfold turn bend
  fun_prop (disch := intro x; positivity)

private theorem turn_deriv (hl : 0 < l) (c : ℝ) : deriv (turn l c) c = -1 := by
  let w := fun x : ℝ => l^2 / (l^2 + (c-x)^2)
  have hw : ContDiff ℝ 1 w := by
    unfold w
    fun_prop (disch := intro x; positivity)
  have hd := (((hasDerivAt_id' c).const_sub c).mul
    (hw.differentiable one_ne_zero c).hasDerivAt).const_add c
  refine hd.deriv.trans ?_
  simp [w, hl.ne']

private def reflected (D : Plane → State) (l c : ℝ) (p : Plane) : State :=
  D (p.1,c) + D (p.1,c) - D (p.1,turn l c p.2)

private theorem reflected_smooth (hd : ContDiff ℝ 1 D) (hl : 0 < l) (c : ℝ) :
    ContDiff ℝ 1 (reflected D l c) := by
  have h₁ := hd.comp (show ContDiff ℝ 1 (fun p : Plane => (p.1,c)) by fun_prop)
  have h₂ := hd.comp (show ContDiff ℝ 1 (fun p : Plane => (p.1,turn l c p.2)) from
    contDiff_fst.prodMk ((turn_smooth hl c).comp contDiff_snd))
  exact (h₁.add h₁).sub h₂

private theorem reflected_apply (hd : ContDiff ℝ 1 D) (hl : 0 < l) (c : ℝ)
    (p v : Plane) :
    fderiv ℝ (reflected D l c) p v =
      fderiv ℝ D (p.1,c) (v.1,0) + fderiv ℝ D (p.1,c) (v.1,0) -
      fderiv ℝ D (p.1,turn l c p.2) (v.1,deriv (turn l c) p.2 * v.2) := by
  have ht : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hx : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hr := ((turn_smooth hl c).differentiable one_ne_zero p.2).hasDerivAt
  have h₁ := (hd.differentiable one_ne_zero (p.1,c)).hasFDerivAt.comp p
    (ht.prodMk (hasFDerivAt_const c p))
  have h₂ := (hd.differentiable one_ne_zero (p.1,turn l c p.2)).hasFDerivAt.comp p
    (ht.prodMk (hr.comp_hasFDerivAt p hx))
  exact DFunLike.congr_fun ((h₁.add h₁).sub h₂).fderiv v

private theorem reflected_match (hd : ContDiff ℝ 1 D) (hl : 0 < l) (c : ℝ)
    (p : Plane) (hx : p.2 = c) :
    reflected D l c p = D p ∧ fderiv ℝ (reflected D l c) p = fderiv ℝ D p := by
  have ht : turn l c c = c := by simp [turn,bend]
  have hp : (p.1,c) = p := by rw [← hx]
  constructor
  · simp only [reflected,hx,ht,hp,add_sub_cancel_right]
  · apply ContinuousLinearMap.ext
    intro v
    rw [reflected_apply hd hl,hx,ht,turn_deriv hl,hp,← map_add,← map_sub]
    exact congrArg (fderiv ℝ D p) (by ext <;> simp)

private theorem reflected_zero (hd : ContDiff ℝ 1 D) (hl : 0 < l)
    (he : ∀ x ∈ Icc a b, D (0,x) = 0 ∧ fderiv ℝ D (0,x) = 0)
    {c x : ℝ} (hc : c ∈ Icc a b) (ht : turn l c x ∈ Icc a b) :
    reflected D l c (0,x) = 0 ∧ fderiv ℝ (reflected D l c) (0,x) = 0 := by
  constructor
  · simp [reflected, (he c hc).1, (he _ ht).1]
  · apply ContinuousLinearMap.ext
    intro v
    rw [reflected_apply hd hl]
    simp [(he c hc).2, (he _ ht).2]

/-- Extend a vanishing first jet from a segment to its supporting line,
without changing the function anywhere over the segment. -/
theorem extend_zero_line {D : Plane → State} {a b : ℝ} (hab : a < b)
    (hd : ContDiff ℝ 1 D)
    (he : ∀ x ∈ Icc a b, D (0,x) = 0 ∧ fderiv ℝ D (0,x) = 0) :
    ∃ R : Plane → State, ContDiff ℝ 1 R ∧
      (∀ p : Plane, p.2 ∈ Icc a b → R p = D p) ∧
      ∀ x, R (0,x) = 0 ∧ fderiv ℝ R (0,x) = 0 := by
  let l := b-a
  have hl : 0 < l := sub_pos.mpr hab
  let L := fun p : Plane => if p.2-a ≤ 0 then reflected D l a p else D p
  have hleft := join_half (u := fun p => p.2-a) (reflected_smooth hd hl a) hd
    (continuous_snd.sub continuous_const)
    (fun p hx => (reflected_match hd hl a p (sub_eq_zero.mp hx)).1)
    (fun p hx => (reflected_match hd hl a p (sub_eq_zero.mp hx)).2)
  have hmid (p : Plane) (hx : a ≤ p.2) :
      L p = D p ∧ fderiv ℝ L p = fderiv ℝ D p := by
    unfold L
    rw [hleft.2]
    rcases hx.eq_or_lt with h | h
    · rw [ite_eq_left (sub_nonpos.mpr h.symm.le),ite_eq_left (sub_nonpos.mpr h.symm.le)]
      exact reflected_match hd hl a p h.symm
    · simp [not_le.mpr (sub_pos.mpr h)]
  have hright (p : Plane) (hx : p.2 = b) :
      L p = reflected D l b p ∧ fderiv ℝ L p = fderiv ℝ (reflected D l b) p := by
    have h₁ := hmid p (hx.symm ▸ hab.le)
    have h₂ := reflected_match hd hl b p hx
    exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩
  obtain ⟨hs,hs'⟩ := join_half (f := L) (u := fun p => p.2-b) hleft.1
    (reflected_smooth hd hl b) (continuous_snd.sub continuous_const)
    (fun p hx => (hright p (sub_eq_zero.mp hx)).1)
    (fun p hx => (hright p (sub_eq_zero.mp hx)).2)
  refine ⟨_,hs,?_,?_⟩
  · intro p hp
    rw [ite_eq_left (sub_nonpos.mpr hp.2)]
    exact (hmid p hp.1).1
  · intro x
    rw [hs']
    by_cases h : x ≤ b
    · rw [ite_eq_left (sub_nonpos.mpr h), ite_eq_left (sub_nonpos.mpr h)]
      rcases le_or_gt a x with hx | hx
      · have hm := hmid (0,x) hx
        rw [hm.1,hm.2]
        exact he x ⟨hx,h⟩
      · unfold L
        rw [hleft.2,ite_eq_left (sub_nonpos.mpr hx.le),ite_eq_left (sub_nonpos.mpr hx.le)]
        apply reflected_zero hd hl he (left_mem_Icc.mpr hab.le)
        obtain ⟨hu,hv⟩ := bend_mem hl (sub_nonneg.mpr hx.le)
        unfold turn
        dsimp only [l] at hv
        constructor <;> linarith
    · have h' := lt_of_not_ge h
      rw [ite_eq_right (not_le.mpr (sub_pos.mpr h')),ite_eq_right (not_le.mpr (sub_pos.mpr h'))]
      apply reflected_zero hd hl he (right_mem_Icc.mpr hab.le)
      obtain ⟨hu,hv⟩ := bend_mem hl (sub_nonneg.mpr h'.le)
      have hneg : bend l (b-x) = -bend l (x-b) := by
        rw [← neg_sub x b]
        simp only [bend, neg_sq, neg_mul]
      rw [turn,hneg]
      dsimp only [l] at hv
      constructor <;> linarith

end Glass.Tilt
