import Next.JumpDrop

open Finset
namespace Glass

/-- Total drops pay for all absolute jumps since the signed weights
telescope. The argument also balances the lost and newly born mass. -/
theorem balanced_drops {ι : Type*} [Fintype ι] (b a u v : ι → ℝ)
    (hb : ∑ i, b i = ∑ i, a i) (hu : ∑ i, u i = ∑ i, v i)
    {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ i, v i - u i ≤ D * max (a i-b i) 0) :
    (∑ i, |u i - v i|) ≤ 2 * D * (∑ i, max (b i - a i) 0) := by
  have hm : (∑ i, max (a i-b i) 0) = ∑ i, max (b i-a i) 0 := by
    apply sub_eq_zero.mp
    refine Eq.trans ?_ (show (∑ i, a i) - ∑ i, b i = (0:ℝ) by rw [hb,sub_self])
    rw [← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    rcases le_total (a i) (b i) with hi|hi
    · rw [max_eq_right (sub_nonpos.mpr hi),max_eq_left (sub_nonneg.mpr hi)]
      ring
    rw [max_eq_right (sub_nonpos.mpr hi),max_eq_left (sub_nonneg.mpr hi)]
    ring
  have he (i : ι) : |u i - v i| ≤
      (u i - v i) + 2 * D * max (a i-b i) 0 := by
    have hn := mul_nonneg hd (le_max_right (a i-b i) 0)
    rw [abs_le]
    constructor <;> linarith only [h i,hn]
  calc
    _ ≤ ∑ i, ((u i - v i) + 2 * D * max (a i-b i) 0) :=
      sum_le_sum fun i _ => he i
    _ = _ := by rw [sum_add_distrib,sum_sub_distrib,hu,sub_self,zero_add,← mul_sum,hm]

end Glass

