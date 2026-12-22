import Next.TiltMaximum
import Next.ExtendSegment
import Next.JoinLineAt
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Section data for restarting the two characteristic families.
The derivative bound is independent of the lengths of the two segments. -/
open Set
namespace Glass.Tilt

theorem join_section {a b c M : ℝ} {f g : Bool → Plane → ℝ} {k : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hk : 0 ≤ k) (hM : 0 ≤ M)
    (hf : ∀ i, ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (f i) (k*(x-b),x) ∧
      ‖fderiv ℝ (f i) (k*(x-b),x)‖ ≤ M)
    (hg : ∀ i, ∀ x ∈ Icc b c, ContDiffAt ℝ 1 (g i) (k*(x-b),x) ∧
      ‖fderiv ℝ (g i) (k*(x-b),x)‖ ≤ M)
    (he : ∀ i, f i (0,b) = g i (0,b) ∧
      fderiv ℝ (f i) (0,b) = fderiv ℝ (g i) (0,b)) :
    ∃ w : Bool → ℝ → ℝ,
      (∀ i, ∀ x ∈ Icc a b, w i x = f i (k*(x-b),x)) ∧
      (∀ i, ∀ x ∈ Icc b c, w i x = g i (k*(x-b),x)) ∧
      (∀ i, ContDiff ℝ 1 (w i)) ∧ (∀ i, UniformContinuous (fderiv ℝ (w i))) ∧
      (∃ B : ℝ, ∀ i x, |w i x| ≤ B) ∧ (∀ i x, ‖fderiv ℝ (w i) x‖ ≤ (1+k)*M) := by
  let α : ℝ → Plane := fun x => (k*(x-b),x)
  have hα : ContDiff ℝ 1 α := by unfold α; fun_prop
  have h₀ : α b = (0,b) := by simp [α]
  have hder (F : Plane → ℝ) (x : ℝ) (h : ContDiffAt ℝ 1 F (α x)) :
      deriv (F ∘ α) x = fderiv ℝ F (α x) (k,1) := by
    have h₁ : HasDerivAt (fun y => k*(y-b)) k x := by
      simpa using ((hasDerivAt_id' x).sub_const b).const_mul k
    have hd : HasDerivAt α (k,1) x := h₁.prodMk (hasDerivAt_id' x)
    exact ((h.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x hd).deriv
  have hbound (F : Plane → ℝ) (x : ℝ)
      (h : ContDiffAt ℝ 1 F (α x) ∧ ‖fderiv ℝ F (α x)‖ ≤ M) :
      |deriv (F ∘ α) x| ≤ (1+k)*M := by
    have hnorm : ‖((k,1) : Plane)‖ ≤ 1+k := by
      rw [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hk,norm_one]
      exact max_le (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_right hk)
    rw [hder F x h.1,← Real.norm_eq_abs,mul_comm (1+k)]
    exact ((fderiv ℝ F (α x)).le_opNorm _).trans (mul_le_mul h.2 hnorm (norm_nonneg _) hM)
  have hv (i : Bool) : (f i ∘ α) b = (g i ∘ α) b := by
    rw [Function.comp_apply,Function.comp_apply,h₀,(he i).1]
  have hd (i : Bool) : deriv (f i ∘ α) b = deriv (g i ∘ α) b := by
    rw [hder _ _ (hf i b ⟨hab,le_rfl⟩).1,hder _ _ (hg i b ⟨le_rfl,hbc⟩).1,h₀,(he i).2]
  let u := fun i x => if x ≤ b then (f i ∘ α) x else (g i ∘ α) x
  have hu (i : Bool) (x : ℝ) (hx : x ∈ Icc a c) :
      ContDiffAt ℝ 1 (u i) x ∧ |deriv (u i) x| ≤ (1+k)*M := by
    obtain ⟨hc,hj⟩ := join_line_at (x := x) (f := f i ∘ α) (g := g i ∘ α)
      (fun h => (hf i x ⟨hx.1,h⟩).1.comp (f := α) x hα.contDiffAt)
      (fun h => (hg i x ⟨h,hx.2⟩).1.comp (f := α) x hα.contDiffAt) (hv i) (hd i)
    refine ⟨hc,?_⟩
    unfold u
    rw [hj]
    split
    · next h => exact hbound _ _ (hf i x ⟨hx.1,h⟩)
    · next h => exact hbound _ _ (hg i x ⟨le_of_not_ge h,hx.2⟩)
  choose w hw hc hU hb hD using fun i => extend_segment (f := u i) (hab.trans hbc)
    (fun x hx => (hu i x hx).1) (fun x hx => (hu i x hx).2)
  refine ⟨w,?_,?_,hc,hU,?_,hD⟩
  · intro i x hx
    exact (hw i (show x ∈ Icc a c from ⟨hx.1,hx.2.trans hbc⟩)).trans (ite_eq_left hx.2)
  · intro i x hx
    refine (hw i (show x ∈ Icc a c from ⟨hab.trans hx.1,hx.2⟩)).trans ?_
    rcases hx.1.eq_or_lt with h|h
    · subst x
      exact (ite_eq_left le_rfl).trans (hv i)
    · exact ite_eq_right h.not_ge
  · choose B hB using hb
    refine ⟨max (B true) (B false),fun i x => (hB i x).trans ?_⟩
    cases i
    · exact le_max_right _ _
    · exact le_max_left _ _

end Glass.Tilt
