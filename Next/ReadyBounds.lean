import Next.ReadySign
import Next.TraceStrength
import Next.ReadyError

open Set Real
namespace Glass.ForwardGrid
variable {n j : ℕ} {γ c b R C D : ℝ} {G : ForwardGrid n c b} {a : G.Input}

theorem Ready.shift_bound (h : G.Ready R a) (hn : 0 < n) (hr : 0 ≤ R) (x : ℝ) :
    |(a.S x - a.z) - G.out a.x 0| ≤ 2 * (R*b^6) := by
  obtain ⟨_,_,_,_,_,ht,_,hm⟩ := h
  have hb : BoundedVariationOn a.S univ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
  have ht' := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  rw [ENNReal.toReal_ofReal (by positivity)] at ht'
  have hN : 2 ≤ n+1 := by omega
  have hi : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have h₁ := (hb.dist_le (mem_univ x) (mem_univ (1/2))).trans ht'
  have h₂ := (midMean_oscillation hN le_rfl (midCell_subset hN (Nat.succ_pos n))
    (hb.mono (subset_univ _)) hi).trans
    ((ENNReal.toReal_mono hb (eVariationOn.mono a.S (subset_univ _))).trans ht')
  have he : midMean (n+1) 0 a.S = G.out a.x 0 + a.z := hm 0
  rw [he,Real.norm_eq_abs] at h₂
  rw [Real.dist_eq] at h₁
  rw [show a.S x - a.z - G.out a.x 0 =
    (a.S x - a.S (1/2)) + (a.S (1/2) - (G.out a.x 0 + a.z)) by ring, two_mul]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem Estimates.trace_bound (h : G.Estimates γ C D j) (a : G.Input) (x : ℝ) :
    ‖middleInterp (G.u a.x) x‖ ≤ ‖G.u a.x 0‖ + C*c^5*b^7 := by
  have ht := h.2.2.2.2.2.2.1 a.x
  unfold middleInterp
  refine (norm_add_le _ _).trans (add_le_add le_rfl
    ((norm_sum_le _ _).trans (le_trans ?_ ht)))
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul,Real.norm_of_nonneg (meanStep_range _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (meanStep_range _).2

theorem Ready.bounds (h : G.Ready R a) (he : G.Estimates γ C D j)
    (hn : 0 < n) (hr : 0 ≤ R) (x : ℝ) :
    |(middleInterp (G.u a.x) x).1| ≤ ‖G.u a.x 0‖ + C*c^5*b^7 ∧
    |a.S x - a.z - (entropy γ (reference γ) + jump γ b)| ≤
      2 * (R*b^6) + |G.out a.x 0 - (entropy γ (reference γ) + jump γ b)| := by
  constructor
  · rw [← Real.norm_eq_abs]
    exact (norm_fst_le _).trans (he.trace_bound a x)
  · exact (abs_sub_le _ (G.out a.x 0) _).trans
      (add_le_add (h.shift_bound hn hr x) le_rfl)

end Glass.ForwardGrid
