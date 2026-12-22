import Paper.Sections.Middle

open Set MeasureTheory Filter
open scoped ENNReal
namespace Glass
variable {N i : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {j : ℕ} {a : ℝ}

theorem midMean_unitStep (hN : 2 ≤ N)
    (ha : |a - (j:ℝ)/N| ≤ 1/(4*(N:ℝ))) (i : ℕ) :
    midMean N i (fun x => if x < a then (0:ℝ) else 1) =
      if i < j then 0 else 1 := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hl,hr⟩ := abs_le.mp ha
  field_simp at hl hr
  have heq : EqOn (fun x => if x < a then (0:ℝ) else 1)
      (fun _ => if i < j then 0 else 1) (midCell N i) := by
    intro x hx
    have hx₁ := (div_lt_iff₀ hp).mp hx.1
    have hx₂ := (lt_div_iff₀ hp).mp hx.2
    by_cases hi : i < j
    · have hij : (i:ℝ) + 1 ≤ j := by exact_mod_cast hi
      have hxa : x < a := (mul_lt_mul_iff_left₀ hp).mp (by linarith)
      simp [hxa,hi]
    · have hij : (j:ℝ) ≤ i := by exact_mod_cast (le_of_not_gt hi)
      have hxa : a < x := (mul_lt_mul_iff_left₀ hp).mp (by linarith)
      simp [not_lt.mpr hxa.le,hi]
  rw [midMean, setIntegral_congr_fun (show MeasurableSet (midCell N i) from
    measurableSet_Ioo) heq, setIntegral_const, midCell_volume hN,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_one_div, div_self (by positivity), one_mul]

theorem midDelta_unitStep (hN : 2 ≤ N) (_hj : 1 ≤ j) (_hjN : j < N)
    (ha : |a - (j:ℝ)/N| ≤ 1/(4*(N:ℝ))) :
    ∀ i : ℕ, 1 ≤ i → i < N →
      midDelta N i (fun x => if x < a then (0:ℝ) else 1) =
        if i = j then 1 else 0 := by
  intro i hi hiN
  rw [midDelta, midMean_unitStep hN ha, midMean_unitStep hN ha]
  split_ifs <;> first | omega | norm_num

theorem midMean_l1 (hN : 2 ≤ N) (hi : i < N) {f g : ℝ → E}
    (hf : IntegrableOn f (Ioo 0 1)) (hg : IntegrableOn g (Ioo 0 1)) :
    ‖midMean N i f - midMean N i g‖ ≤
      2*(N:ℝ) * ∫ x in Ioo (0:ℝ) 1, ‖f x - g x‖ := by
  have hs := midCell_subset hN hi
  rw [midMean, midMean, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
    ← integral_sub (hf.mono_set hs) (hg.mono_set hs)]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (by positivity)
  exact setIntegral_mono_set (f := fun x => ‖f x - g x‖) (μ := volume) (t := Ioo 0 1)
    (hf.sub hg).norm (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ hx => hs hx)

theorem midDelta_l1 (hN : 2 ≤ N) (hi : i < N) {f g : ℝ → E}
    (hf : IntegrableOn f (Ioo 0 1)) (hg : IntegrableOn g (Ioo 0 1)) :
    ‖midDelta N i f - midDelta N i g‖ ≤
      4*(N:ℝ) * ∫ x in Ioo (0:ℝ) 1, ‖f x - g x‖ := by
  rw [midDelta, midDelta, sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ((add_le_add (midMean_l1 hN hi hf hg)
    (midMean_l1 hN (show i-1 < N by omega) hf hg)).trans_eq ?_)
  ring

end Glass
