import Recheck.Family

noncomputable section
open Set Real Filter
namespace Glass.Green12
open Reverse12.Weighted.RateMap

-- TeX 425–448. The five-pass budget need only hold at matching markers.
-- Continuously extend the admissible input to the whole trial domain.
def cost {n : ℕ} (u : Fin (n+1) → ℝ × ℝ) (c b : ℝ) :=
  (∑ i, pairLength (meanJumps u i)) / (c*b)

theorem cap_samples {n : ℕ} {c b a : ℝ} (ha : 0 < a) :
    ∃ cap : (Fin (n+1) → ℝ × ℝ) → Fin (n+1) → ℝ × ℝ, Continuous cap ∧
      (∀ u, cost (cap u) c b ≤ a) ∧ (∀ u, cost u c b ≤ a → cap u = u) := by
  have h : Continuous (fun u : Fin (n+1) → ℝ × ℝ => cost u c b) := by
    unfold cost
    refine (continuous_finsetSum _ fun i _ => ?_).div_const _
    unfold pairLength meanJumps
    fun_prop
  let r (u : Fin (n+1) → ℝ × ℝ) := a / max a (cost u c b)
  have hp (u : Fin (n+1) → ℝ × ℝ) : 0 < max a (cost u c b) := ha.trans_le (le_max_left _ _)
  have hr : Continuous r := continuous_const.div (continuous_const.max h) (fun u => (hp u).ne')
  refine ⟨fun u => r u • u,hr.smul continuous_id,?_,?_⟩
  · intro u
    have hn : 0 ≤ r u := (div_pos ha (hp u)).le
    have he (i : Fin n) :
        pairLength (meanJumps (r u • u) i) = r u * pairLength (meanJumps u i) := by
      have hs : meanJumps (r u • u) i = r u • meanJumps u i := by
        simp only [meanJumps,Pi.smul_apply,smul_sub]
      rw [hs,pairLength_euclidean,pairLength_euclidean]
      have hv : (!₂[(r u • meanJumps u i).1,(r u • meanJumps u i).2] : EuclideanSpace ℝ (Fin 2)) =
          r u • (!₂[(meanJumps u i).1,(meanJumps u i).2] : EuclideanSpace ℝ (Fin 2)) := by
        ext j
        fin_cases j <;> rfl
      rw [hv,norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]
    simp only [cost,he,← Finset.mul_sum,mul_div_assoc]
    change r u * cost u c b ≤ a
    exact (mul_le_mul_of_nonneg_left (le_max_right a _) hn).trans_eq (div_mul_cancel₀ _ (hp u).ne')
  · intro u hu
    simp only [r,max_eq_left hu,div_self ha.ne',one_smul]

end Glass.Green12
