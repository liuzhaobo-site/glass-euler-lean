import Paper.Sections.Variation

/-! Middle-half averages on the unit interval, §5. Indices start at zero;
the increment across the boundary i/N is indexed by i. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Glass

def midCell (N i : ℕ) := Ioo (((i:ℝ)+1/4)/N) (((i:ℝ)+3/4)/N)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def midMean (N i : ℕ) (f : ℝ → E) := (2*(N:ℝ)) • ∫ x in midCell N i, f x

def midDelta (N i : ℕ) (f : ℝ → E) := midMean N i f - midMean N (i-1) f

variable {N i : ℕ}

private theorem mid_pos (hN : 2 ≤ N) : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)

private theorem mid_order (hN : 2 ≤ N) (i : ℕ) :
    ((i:ℝ)+1/4)/N ≤ ((i:ℝ)+3/4)/N :=
  div_le_div_of_nonneg_right (by linarith) (mid_pos hN).le

private theorem mid_closed (hN : 2 ≤ N) (hi : i < N) :
    Icc (((i:ℝ)+1/4)/N) (((i:ℝ)+3/4)/N) ⊆ Ioo (0:ℝ) 1 := by
  have hn := mid_pos hN
  have h : (i:ℝ) + 1 ≤ N := by exact_mod_cast hi
  intro t ht
  refine ⟨lt_of_lt_of_le (by positivity) ht.1, ht.2.trans_lt ?_⟩
  rw [div_lt_iff₀ hn]
  linarith

theorem midCell_subset (hN : 2 ≤ N) (hi : i < N) : midCell N i ⊆ Ioo (0:ℝ) 1 :=
  Ioo_subset_Icc_self.trans (mid_closed hN hi)

theorem midCell_volume (hN : 2 ≤ N) (i : ℕ) :
    volume.real (midCell N i) = 1 / (2 * (N:ℝ)) := by
  rw [midCell, Real.volume_real_Ioo_of_le (mid_order hN i)]
  ring

private theorem mid_shift (hN : 2 ≤ N) (i : ℕ) (f : ℝ → E) :
    midMean N i f = (2*(N:ℝ)) • ∫ x in midCell N 0, f (x + (i:ℝ)/N) := by
  unfold midMean midCell
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (mid_order hN i),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (mid_order hN 0),
    intervalIntegral.integral_comp_add_right]
  have h (x : ℝ) : (((0:ℕ):ℝ) + x)/N + (i:ℝ)/N = ((i:ℝ)+x)/N := by push_cast; ring
  rw [h, h]

omit [NormedSpace ℝ E] in
private theorem mid_point_sum {f : ℝ → E} (hN : 2 ≤ N) (hf : BoundedVariationOn f (Ioo 0 1))
    {x : ℝ} (hx : x ∈ midCell N 0) :
    ∑ j ∈ Finset.range (N-1), ‖f (x + ((j+1:ℕ):ℝ)/N) - f (x + (j:ℝ)/N)‖ ≤
      (eVariationOn f (Ioo 0 1)).toReal := by
  let u : ℕ → ℝ := fun j => x + (j:ℝ)/N
  have hu : Monotone u := fun a b hab => add_le_add_right
    (div_le_div_of_nonneg_right (by exact_mod_cast hab) (mid_pos hN).le) x
  have hm (j : ℕ) (hj : j ≤ N-1) : u j ∈ Ioo (0:ℝ) 1 := by
    apply midCell_subset hN (show j < N by omega)
    have h (y : ℝ) : ((j:ℝ)+y)/N = (((0:ℕ):ℝ) + y)/N + (j:ℝ)/N := by push_cast; ring
    rw [midCell,h,h]
    exact ⟨add_lt_add_left hx.1 _,add_lt_add_left hx.2 _⟩
  have ht := ENNReal.toReal_mono hf
    (eVariationOn.sum_le_of_monotoneOn_Iic (hu.monotoneOn _) hm)
  rw [ENNReal.toReal_sum (fun _ _ => edist_ne_top _ _)] at ht
  simpa only [← dist_edist, dist_eq_norm_sub, u] using ht

omit [NormedSpace ℝ E] in
private theorem mid_integrable {f : ℝ → E} (hN : 2 ≤ N) (hf : BoundedVariationOn f (Ioo 0 1))
    (hi : i < N) : IntegrableOn (fun x => f (x + (i:ℝ)/N)) (midCell N 0) := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (mid_order hN 0)).mp
  apply (IntervalIntegrable.comp_add_right_iff).mpr
  have h (x : ℝ) : (((0:ℕ):ℝ) + x)/N + (i:ℝ)/N = ((i:ℝ)+x)/N := by push_cast; ring
  rw [h, h]
  apply hf.intervalIntegrable
  rw [uIcc_of_le (mid_order hN i)]
  exact mid_closed hN hi

theorem mid_variation [CompleteSpace E] (hN : 2 ≤ N) {f : ℝ → E}
    (hf : BoundedVariationOn f (Ioo 0 1)) :
    ∑ i ∈ Finset.Ico 1 N, ‖midDelta N i f‖ ≤ (eVariationOn f (Ioo 0 1)).toReal := by
  let D := fun (j : ℕ) (x : ℝ) => f (x + ((j+1:ℕ):ℝ)/N) - f (x + (j:ℝ)/N)
  let J := Finset.range (N-1)
  let V := (eVariationOn f (Ioo 0 1)).toReal
  have hJ {j : ℕ} (hj : j ∈ J) : j+1 < N := by
    have := Finset.mem_range.mp hj
    omega
  have hi (j : ℕ) (hj : j ∈ J) : Integrable (fun x => ‖D j x‖) (volume.restrict (midCell N 0)) :=
    ((mid_integrable hN hf (hJ hj)).sub (mid_integrable hN hf (Nat.lt_of_succ_lt (hJ hj)))).norm
  have hn := mid_pos hN
  have hΔ (j : ℕ) (hj : j ∈ J) :
      ‖midDelta N (1+j) f‖ ≤ (2*(N:ℝ)) * ∫ x in midCell N 0, ‖D j x‖ := by
    rw [midDelta, Nat.add_comm 1 j, Nat.add_sub_cancel, mid_shift hN, mid_shift hN,
      ← smul_sub, ← integral_sub (mid_integrable hN hf (hJ hj))
        (mid_integrable hN hf (Nat.lt_of_succ_lt (hJ hj))), norm_smul,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
  rw [Finset.sum_Ico_eq_sum_range]
  apply (Finset.sum_le_sum hΔ).trans
  rw [← Finset.mul_sum, ← integral_finsetSum J hi]
  have hc : IntegrableOn (fun _ : ℝ => V) (midCell N 0) := by
    unfold midCell
    exact integrableOn_const (by simp)
  have hsum : (∫ x in midCell N 0, ∑ j ∈ J, ‖D j x‖) ≤ ∫ _ in midCell N 0, V :=
    setIntegral_mono_on (integrable_finsetSum J hi) hc measurableSet_Ioo
      (fun _ hx => mid_point_sum hN hf hx)
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*(N:ℝ))).trans_eq
  rw [setIntegral_const, midCell_volume hN, smul_eq_mul, ← mul_assoc,
    mul_one_div_cancel (by positivity : 2*(N:ℝ) ≠ 0), one_mul]

end Glass
