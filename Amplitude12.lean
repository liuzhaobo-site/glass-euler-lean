import OffsetCont12
open Set MeasureTheory Real Metric Finset Filter
open scoped NNReal ContDiff
noncomputable section
namespace Glass.New12
variable {γ b b' : ℝ} {n : ℕ} {w w' z : Fin n → ℝ} {f g : Profile}

theorem trainQ_difference (x : ℝ) :
    |trainQ b w z x-trainQ b' w' z x| ≤ |b-b'|+∑ i,|w i-w' i| := by
  rw [trainQ,trainQ,add_sub_add_comm,← sum_sub_distrib]
  refine (abs_add_le _ _).trans (add_le_add_right ((abs_sum_le_sum_abs _ _).trans ?_) _)
  apply sum_le_sum
  intro i hi
  by_cases h : x < -z i
  · simp [h]
  · simp [h,abs_nonneg]

theorem amplitude_pointwise {J : ℝ≥0} (hJ : LipschitzOnWith J (trainState γ) (Set.Icc (0:ℝ) 2))
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hbb : 0 ≤ b') (hbb' : b' ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i)
    (hs : ∑ i,w i ≤ b) (hs' : ∑ i,w' i ≤ b') (x : ℝ) :
      ‖train γ b w z f x - train γ b' w' z g x‖ ≤
        (J:ℝ)*(|b-b'|+∑ i,|w i-w' i|) +
          (Ioo (0:ℝ) 1).indicator (fun x => ‖f x-g x‖) x := by
  have hC : 0 ≤ (J:ℝ)*(|b-b'|+∑ i,|w i-w' i|) := by positivity
  have hq {d : ℝ} {v : Fin n → ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
      (hv : ∀ i, 0 ≤ v i) (hsv : ∑ i,v i ≤ d) : trainQ d v z x ∈ Set.Icc (0:ℝ) 2 := by
    unfold trainQ
    constructor
    · exact add_nonneg hd (sum_nonneg fun i _ => by split <;> simp [hv i])
    · have hh : (∑ i, if x < -z i then v i else 0) ≤ ∑ i,v i :=
        sum_le_sum fun i _ => by split <;> simp [hv i]
      linarith
  unfold train
  by_cases h : x ∈ Ioo (0:ℝ) 1
  · simp only [h,ite_true,indicator_of_mem]
    linarith
  rw [if_neg h,if_neg h,Set.indicator_of_notMem h,add_zero]
  split
  · refine (hJ.norm_sub_le (hq hb hb' hw hs) (hq hbb hbb' hw' hs')).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (trainQ_difference x) J.coe_nonneg
  · simpa using hC

end Glass.New12
