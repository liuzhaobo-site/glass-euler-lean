import Next.EndRamp
import Next.JoinLineAt
import Next.CompactField
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

open Set
namespace Glass.Tilt

/-- Global initial datum with unchanged first-derivative budget on a compact segment. -/
theorem extend_segment {a b M : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 f x) (hd : ∀ x ∈ Icc a b, |deriv f x| ≤ M) :
    ∃ g : ℝ → ℝ, EqOn g f (Icc a b) ∧ ContDiff ℝ 1 g ∧
      UniformContinuous (fderiv ℝ g) ∧ (∃ B, ∀ x, |g x| ≤ B) ∧
      ∀ x, ‖fderiv ℝ g x‖ ≤ M := by
  obtain ⟨r,hr,h₀,h₁,hb,hz,hs⟩ := end_ramp
  let l := fun t : ℝ => f a - deriv f a * r (a-t)
  let u := fun t : ℝ => f b + deriv f b * r (t-b)
  have hl : ContDiff ℝ 1 l := by unfold l; fun_prop
  have hu : ContDiff ℝ 1 u := by unfold u; fun_prop
  have dl (x : ℝ) : deriv l x = deriv f a * deriv r (a-x) := by
    have ht := ((hr.differentiable one_ne_zero (a-x)).hasDerivAt.comp x
      ((hasDerivAt_id' x).const_sub a)).const_mul (deriv f a)
    simpa [l,Function.comp_def] using (ht.const_sub (f a)).deriv
  have du (x : ℝ) : deriv u x = deriv f b * deriv r (x-b) := by
    have ht := ((hr.differentiable one_ne_zero (x-b)).hasDerivAt.comp x
      ((hasDerivAt_id' x).sub_const b)).const_mul (deriv f b)
    simpa [u,Function.comp_def] using (ht.const_add (f b)).deriv
  let v := fun x => if x ≤ a then l x else f x
  have hla : l a = f a := by simp [l,h₀]
  have hv (x : ℝ) (hx : x ≤ b) :
      ContDiffAt ℝ 1 v x ∧ deriv v x = if x ≤ a then deriv l x else deriv f x :=
    join_line_at (fun _ => hl.contDiffAt) (fun h => hf x ⟨h,hx⟩) hla
      (by rw [dl,sub_self,h₁,mul_one])
  have hvf (x : ℝ) (hx : x ∈ Icc a b) : v x = f x := by
    rcases hx.1.eq_or_lt with h|h
    · rw [← h]; simp [v,hla]
    · simp [v,h.not_ge]
  have hvb : deriv v b = deriv f b := by
    rw [(hv b le_rfl).2]
    split
    · next h =>
        have e := hab.antisymm h
        rw [dl,e,sub_self,h₁,mul_one]
    · rfl
  let g := fun x => if x ≤ b then v x else u x
  have hba : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have haa : a ∈ Icc a b := ⟨le_rfl,hab⟩
  obtain ⟨hg,dg⟩ := join_line (f := v) (g := u) (a := b)
    (fun x h => (hv x h).1) (fun _ _ => hu.contDiffAt)
    (by rw [hvf b hba]; simp [u,h₀]) (by rw [hvb,du,sub_self,h₁,mul_one])
  have hdg (x : ℝ) : deriv g x =
      if x ≤ b then (if x ≤ a then deriv f a * deriv r (a-x) else deriv f x)
      else deriv f b * deriv r (x-b) := by
    unfold g
    rw [dg,du]
    split
    · next h => rw [(hv x h).2,dl]
    · rfl
  have heq : EqOn g f (Icc a b) := by
    intro x hx
    exact (if_pos hx.2).trans (hvf x hx)
  have ht : HasCompactSupport (fderiv ℝ g) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := a-1) (b := b+1)) ?_
    intro x hx
    apply norm_eq_zero.mp
    rw [← norm_deriv_eq_norm_fderiv,hdg]
    rcases not_and_or.mp (show ¬(a-1 ≤ x ∧ x ≤ b+1) from hx) with h|h
    · rw [if_pos (by linarith : x ≤ b),if_pos (by linarith : x ≤ a),
        hz _ (by linarith),mul_zero,norm_zero]
    · rw [if_neg (by linarith : ¬ x ≤ b),hz _ (by linarith),mul_zero,norm_zero]
  have hm : 0 ≤ M := (abs_nonneg _).trans (hd a haa)
  have bound (x : ℝ) (hx : x ∈ Icc a b) (t : ℝ) (h : 0 ≤ t) : |deriv f x * r t| ≤ M := by
    rw [abs_mul]
    exact (mul_le_mul (hd x hx) (hs _ h) (abs_nonneg _) hm).trans_eq (mul_one _)
  refine ⟨g,heq,hg,ht.uniformContinuous_of_continuous (hg.continuous_fderiv one_ne_zero),?_,?_⟩
  · obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (show ContinuousOn f (Icc a b) from fun x h => (hf x h).continuousAt.continuousWithinAt)
    have hB' (x : ℝ) (hx : x ∈ Icc a b) : |f x| ≤ B := by
      simpa only [Real.norm_eq_abs] using hB x hx
    refine ⟨B+M,fun x => ?_⟩
    by_cases hx : x ≤ b
    · by_cases h : x ≤ a
      · change |if x ≤ b then v x else u x| ≤ _
        rw [if_pos hx,show v x = l x from if_pos h]
        exact (abs_sub _ _).trans (add_le_add (hB' a haa) (bound a haa _ (sub_nonneg.mpr h)))
      · have hmem : x ∈ Icc a b := ⟨le_of_not_ge h,hx⟩
        rw [heq hmem]
        exact (hB' x hmem).trans (le_add_of_nonneg_right hm)
    · rw [show g x = u x from if_neg hx]
      exact (abs_add_le _ _).trans (add_le_add (hB' b hba)
        (bound b hba _ (sub_nonneg.mpr (le_of_not_ge hx))))
  · intro x
    rw [← norm_deriv_eq_norm_fderiv,Real.norm_eq_abs,hdg]
    split
    · next h =>
        split
        · rw [abs_mul]
          exact (mul_le_mul (hd a haa) (hb _) (abs_nonneg _) hm).trans_eq (mul_one _)
        · next h' => exact hd x ⟨le_of_not_ge h',h⟩
    · rw [abs_mul]
      exact (mul_le_mul (hd b hba) (hb _) (abs_nonneg _) hm).trans_eq (mul_one _)

end Glass.Tilt

