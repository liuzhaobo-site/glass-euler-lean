import Paper.Sections.ScaleTarget
import Mathlib.Algebra.Order.Group.MinMax

/-! §8.4. Bound the masses used in the reconstruction without bounding
negative signed balances. The target formula acts on W/B, so the weight
fed to it is B times the positive part of each coordinate. -/
noncomputable section
open Set Finset
open scoped NNReal
namespace Glass

variable {ι : Type*} [Fintype ι] {B : ℝ} {m : ι → ℝ}

def positiveTotal (m : ι → ℝ) := ∑ i, max (m i) 0

theorem positiveTotal_lipschitz :
    LipschitzWith (Fintype.card ι) (positiveTotal (ι := ι)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,positiveTotal,positiveTotal,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, dist x y := by
      refine sum_le_sum fun i _ => (abs_max_sub_max_le_abs _ _ _).trans ?_
      simpa only [Real.dist_eq] using dist_le_pi_dist x y i
    _ = _ := by simp

theorem positiveTotal_continuous : Continuous (positiveTotal (ι := ι)) :=
  positiveTotal_lipschitz.continuous

def retractBalance (B : ℝ) (m : ι → ℝ) (i : ι) :=
  min (m i) 0 + scaledTarget (fun j => max (m j) 0 * B) B i

theorem retractBalance_apply (hB : 0 < B) (m : ι → ℝ) (i : ι) :
    retractBalance B m i = min (m i) 0 + B / max B (positiveTotal m) * max (m i) 0 := by
  simp only [retractBalance,scaledTarget,mul_div_cancel_right₀ _ hB.ne',positiveTotal]

theorem retractBalance_nonpos (i : ι) (hi : m i ≤ 0) :
    retractBalance B m i = m i := by
  simp [retractBalance,scaledTarget,max_eq_right hi,min_eq_left hi]

theorem retractBalance_total (hB : 0 < B) (m : ι → ℝ) :
    positiveTotal (retractBalance B m) = min B (positiveTotal m) := by
  have he (i : ι) : max (retractBalance B m i) 0 =
      scaledTarget (fun j => max (m j) 0 * B) B i := by
    rcases le_total (m i) 0 with h|h
    · rw [retractBalance_nonpos i h,max_eq_right h]
      simp [scaledTarget,max_eq_right h]
    · rw [retractBalance,min_eq_right h,zero_add,max_eq_left]
      exact scaledTarget_nonneg hB (fun j => mul_nonneg (le_max_right _ _) hB.le) _
  unfold positiveTotal
  simp_rw [he]
  rw [scaledTarget_sum_eq hB]
  simp only [mul_div_cancel_right₀ _ hB.ne']

theorem retractBalance_mem (hB : 0 < B) (m : ι → ℝ) :
    positiveTotal (retractBalance B m) ≤ B := by
  rw [retractBalance_total hB]
  exact min_le_left _ _

theorem retractBalance_eq (hB : 0 < B) (hm : positiveTotal m ≤ B) :
    retractBalance B m = m := by
  funext i
  rw [retractBalance_apply hB,max_eq_left hm,div_self hB.ne',one_mul]
  rcases le_total (m i) 0 with h|h
  · rw [max_eq_right h,min_eq_left h,add_zero]
  · rw [max_eq_left h,min_eq_right h,zero_add]

private theorem balance_scale_diff {u v x y : ℝ} (hB : 0 < B)
    (hu : B ≤ u) (hv : B ≤ v) (hy : 0 ≤ y) (hyv : y ≤ v) :
    |B/u * x - B/v * y| ≤ |x-y| + |u-v| := by
  have hu' := hB.trans_le hu
  have hv' := hB.trans_le hv
  have hscale (z : ℝ) : |B/u * z| ≤ |z| := by
    rw [abs_mul,abs_of_nonneg (div_nonneg hB.le hu'.le)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hu').mpr hu)
  refine (abs_sub_le _ (B/u*y) _).trans (add_le_add ?_ ?_)
  · rw [← mul_sub]
    exact hscale _
  · rw [← sub_mul,abs_mul,abs_of_nonneg hy]
    calc
      _ ≤ |B/u-B/v| * v := mul_le_mul_of_nonneg_left hyv (abs_nonneg _)
      _ = |(B/u-B/v) * v| := by rw [abs_mul,abs_of_pos hv']
      _ = |B/u * (v-u)| := by rw [sub_mul,mul_sub,div_mul_cancel₀ _ hu'.ne',div_mul_cancel₀ _ hv'.ne']
      _ ≤ |u-v| := (hscale _).trans_eq (abs_sub_comm _ _)

theorem retractBalance_lipschitz (hB : 0 < B) :
    LipschitzWith (2 + Fintype.card ι) (retractBalance (ι := ι) B) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
  have ht : |max B (positiveTotal x) - max B (positiveTotal y)| ≤
      (Fintype.card ι : ℝ) * dist x y := by
    rw [max_comm B,max_comm B]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    simpa only [Real.dist_eq,NNReal.coe_natCast] using positiveTotal_lipschitz.dist_le_mul x y
  have hi : |x i-y i| ≤ dist x y := by simpa only [Real.dist_eq] using dist_le_pi_dist x y i
  have hn : |min (x i) 0 - min (y i) 0| ≤ dist x y := by
    refine le_trans ?_ hi
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul,id_eq] using
      (LipschitzWith.id.min_const (0:ℝ)).dist_le_mul (x i) (y i)
  have hy : max (y i) 0 ≤ positiveTotal y :=
    single_le_sum (f := fun j => max (y j) 0) (fun _ _ => le_max_right _ _) (mem_univ i)
  rw [Real.dist_eq,retractBalance_apply hB,retractBalance_apply hB,add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add hn
    ((balance_scale_diff hB (le_max_left _ _) (le_max_left _ _) (le_max_right _ _)
      (hy.trans (le_max_right _ _))).trans
        (add_le_add ((abs_max_sub_max_le_abs _ _ _).trans hi) ht))).trans_eq ?_)
  push_cast
  ring

end Glass
