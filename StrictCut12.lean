import Paper.Sections.CutWeight

/-! The cut used in back_family also satisfies the strict increase
specified before (7.5). The grouping argument itself only needs the
weaker IsCutProfile conditions. -/
open Real Set
namespace Glass.Reverse12

theorem strict_cut : StrictMonoOn smoothTransition (Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with e|hp
  · rw [← e,smoothTransition.zero]
    exact smoothTransition.pos_of_pos (hx.1.trans_lt hxy)
  have h₁ : expNegInvGlue x < expNegInvGlue y := by
    rw [expNegInvGlue,expNegInvGlue,ite_eq_right hp.not_ge,ite_eq_right (hp.trans hxy).not_ge]
    rw [exp_lt_exp,neg_lt_neg_iff,← one_div,← one_div]
    exact one_div_lt_one_div_of_lt hp hxy
  have h₂ : expNegInvGlue (1-y) ≤ expNegInvGlue (1-x) :=
    expNegInvGlue.monotone (sub_le_sub le_rfl hxy.le)
  rw [smoothTransition,smoothTransition,div_lt_div_iff₀ (smoothTransition.pos_denom x)
    (smoothTransition.pos_denom y)]
  have h₃ := mul_lt_mul_of_pos_right h₁ (expNegInvGlue.pos_of_pos
    (sub_pos.mpr (hxy.trans_le hy.2)))
  linarith only [h₃,mul_le_mul_of_nonneg_left h₂ (expNegInvGlue.nonneg x)]

end Glass.Reverse12
