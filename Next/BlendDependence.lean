import Paper.Sections.Blend

/-! §§7.2, 8.4. Dependence of the effective mass on the weights and
the current masses. No sign condition on the mass vector is needed. -/
open Set Finset
open scoped NNReal
namespace Glass

variable {ι : Type*} [Fintype ι]

theorem blendMass_continuous (i : ι) :
    Continuous (fun z : (ι → ι → ℝ) × (ι → ℝ) => blendMass z.1 z.2 i) := by
  unfold blendMass
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
      ((continuous_apply j).comp continuous_snd)

theorem blendMass_joint :
    Continuous (fun z : (ι → ι → ℝ) × (ι → ℝ) => blendMass z.1 z.2) :=
  continuous_pi blendMass_continuous

theorem blendMass_sub_le {p : ι → ι → ℝ} (hp : ∀ i j, p i j ∈ Icc (0:ℝ) 1)
    (m m' : ι → ℝ) (i : ι) :
    |blendMass p m i - blendMass p m' i| ≤ ∑ j, |m j - m' j| := by
  rw [blendMass,blendMass,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (hp i j).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hp i j).2

theorem blendMass_lipschitz {p : ι → ι → ℝ} (hp : ∀ i j, p i j ∈ Icc (0:ℝ) 1) :
    LipschitzWith (Fintype.card ι) (blendMass p) := by
  apply LipschitzWith.of_dist_le_mul
  intro m m'
  refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
  rw [Real.dist_eq]
  refine (blendMass_sub_le hp m m' i).trans ?_
  calc
    _ ≤ ∑ _j : ι, dist m m' := sum_le_sum fun j _ => by
      simpa only [Real.dist_eq] using dist_le_pi_dist m m' j
    _ = _ := by simp

end Glass
