import Next.TiltDeviation

/-! Uniform estimates on bounded sets of pressure, velocity and entropy.
The same constant controls both orientations and all admissible entropies. -/

open Real Metric
open scoped NNReal ContDiff
namespace Glass.Tilt

variable {γ : ℝ}

theorem invariant_lip (hg : 1 < γ) (M : ℝ) :
    ∃ K : ℝ≥0, ∀ i : Bool, ∀ u v : ℝ × ℝ, ∀ S : ℝ,
      ‖u‖ ≤ M → ‖v‖ ≤ M → |S| ≤ M →
      |zInvariant γ (orientation i) u.1 u.2 S - zInvariant γ (orientation i) v.1 v.2 S| ≤
        K * dist u v := by
  let F (i : Bool) (p : (ℝ × ℝ) × ℝ) := zInvariant γ (orientation i) p.1.1 p.1.2 p.2
  have hF (i : Bool) : ContDiff ℝ ∞ (F i) := by
    unfold F
    simp only [zInvariant_eq hg,zGap,gasH,div_eq_mul_inv]
    fun_prop
  let D := closedBall (0 : (ℝ × ℝ) × ℝ) M
  have hc : Convex ℝ D := convex_closedBall _ _
  have hk : IsCompact D := isCompact_closedBall _ _
  choose L hL using fun i => (hF i).contDiffOn.exists_lipschitzOnWith (by decide) hc hk
  refine ⟨max (L false) (L true),?_⟩
  intro i u v S hu hv hs
  have hmem (z : ℝ × ℝ) (hz : ‖z‖ ≤ M) : (z,S) ∈ D := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
    exact max_le hz hs
  have hle : L i ≤ max (L false) (L true) := by
    cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h := ((hL i).weaken hle).dist_le_mul _ (hmem u hu) _ (hmem v hv)
  rw [Real.dist_eq,Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at h
  exact h

theorem gap_floor (hg : 1 < γ) (M : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ q S : ℝ, |q| ≤ M → |S| ≤ M → m ≤ zGap γ q S := by
  refine ⟨zGap γ (-M) (-M),zGap_pos hg _ _,?_⟩
  intro q S hq hs
  refine le_trans ?_ ((zGap_strictMono hg S).monotone (abs_le.mp hq).1)
  have hb : 0 < beta γ := by
    have hγ : 0 < γ := zero_lt_one.trans hg
    unfold beta
    positivity
  unfold zGap gasH
  exact div_le_div_of_nonneg_right
    (exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_le.mp hs).1 hb.le)))
    (mul_nonneg (sqrt_nonneg _) (alpha_bounds hg).1.le)

end Glass.Tilt
