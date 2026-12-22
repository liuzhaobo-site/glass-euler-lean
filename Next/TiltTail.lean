import Next.InitialChart

/-! §6.2. The tilted Cauchy datum is smooth on the whole line and
constant on both closed tails, possibly with different values. -/
open scoped ContDiff
namespace Glass.ForwardGrid

variable {γ R c b : ℝ} {n : ℕ} {G : ForwardGrid n c b} {a : G.Input}

theorem Ready.tilt_tail (h : G.Ready R a) (hg : 1 < γ) :
    let V := fun x => tiltMap hg (a.param x)
    ContDiff ℝ ∞ V ∧ (∀ x ≤ (-1/4:ℝ), V x = V (-1/4)) ∧
      ∀ x ≥ (5/4:ℝ), V x = V (5/4) := by
  intro V
  have hp : ContDiff ℝ ∞ a.param :=
    contDiff_const.prodMk ((middleInterp_smooth (G.u a.x)).prodMk (h.2.1.sub contDiff_const))
  refine ⟨(tilt_smooth hg).comp hp,?_,?_⟩
  · intro x hx
    have hl : -1/4 ≤ (3/4)/(n+1:ℝ) :=
      le_trans (by norm_num : (-1:ℝ)/4 ≤ 0) (by positivity)
    unfold V
    rw [Input.param,Input.param,middleInterp_left _ (hx.trans hl),middleInterp_left _ hl,
      h.2.2.2.1 x hx]
  · intro x hx
    have hr : ((n:ℝ)+1/4)/(n+1:ℝ) ≤ 5/4 := by
      apply (div_le_iff₀ (by positivity : 0 < (n+1:ℝ))).mpr
      linarith only [Nat.cast_nonneg (α := ℝ) n]
    unfold V
    rw [Input.param,Input.param,middleInterp_right _ (hr.trans hx),middleInterp_right _ hr,
      h.2.2.2.2.1 x hx]

end Glass.ForwardGrid
