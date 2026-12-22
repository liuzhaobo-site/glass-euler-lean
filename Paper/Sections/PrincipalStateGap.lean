import Paper.Sections.PrincipalCurveBound

/-! §9.3. Use the frozen field as the coefficient of the difference equation.
Only the actual state, not the actual generator density, needs a pointwise bound. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {a b γ ε p v S m K B : ℝ} {Q : ℝ → ℝ} {Z R : ℝ → GasMatrix}

theorem principal_state_gap (hQ : Continuous Q) (hn : ∀ y ∈ Icc a b, 0 ≤ Q y)
    (hm : (∫ y in a..b, Q y) = m) (hR : ‖shockField γ ε m‖ ≤ K)
    (hc : ContinuousOn R (Icc a b)) (hz : ∀ y ∈ Icc a b, HasDerivAt Z (Z y * R y) y)
    (ha : Z a = gasMatrix γ p v S) (hB : ∀ y ∈ Icc a b, ‖Z y‖ ≤ B)
    {x : ℝ} (hx : x ∈ Icc a b) :
    ‖Z x - principalCurve γ ε p v S m (∫ y in a..x, Q y)‖ ≤
      B * exp (K*m) * (∫ y in a..b, ‖R y - Q y • shockField γ ε m‖) := by
  have hab := hx.1.trans hx.2
  have hB' := (norm_nonneg _).trans (hB a (left_mem_Icc.mpr hab))
  let W := fun y => principalCurve γ ε p v S m (∫ z in a..y, Q z)
  let A := fun y => Q y • shockField γ ε m
  have hw : ∀ y, HasDerivAt W (W y * A y) y :=
    principal_curve_spatial_deriv γ ε p v S m a hQ
  have hA : Continuous A := hQ.smul continuous_const
  have hW : Continuous W := continuous_iff_continuousAt.mpr fun y => (hw y).continuousAt
  have hZ : ContinuousOn Z (Icc a b) := fun y hy => (hz y hy).continuousAt.continuousWithinAt
  let f := fun y => ‖Z (projIcc a b hab y) - W (projIcc a b hab y)‖
  have hf : Continuous f := ((hZ.sub hW.continuousOn).norm).comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun y => (projIcc a b hab y).2)
  have feq (y) (hy : y ∈ Icc a b) : f y = ‖Z y - W y‖ := by
    unfold f
    rw [projIcc_of_mem hab hy]
  let D := fun y => ‖R y - A y‖
  have hD : ContinuousOn D (Icc a b) := (hc.sub hA.continuousOn).norm
  have hI : IntervalIntegrable D volume a b := hD.intervalIntegrable_of_Icc hab
  have hi (t) (ht : t ∈ Icc a x) :
      f t ≤ B * (∫ y in a..b, D y) + ∫ y in a..t, f y * ‖A y‖ := by
    have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl (ht.2.trans hx.2)
    have hd : IntervalIntegrable (fun y => Z y * R y - W y * A y) volume a t :=
      (((hZ.mul hc).sub (hW.mul hA).continuousOn).mono sub).intervalIntegrable_of_Icc ht.1
    have he : (∫ y in a..t, Z y * R y - W y * A y) = Z t - W t := by
      have h₀ : Z a - W a = 0 := by simp [ha,W,principalCurve]
      have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => Z y - W y)
        (fun y hy => (hz y (sub (by rwa [uIcc_of_le ht.1] at hy))).sub (hw y)) hd
      rwa [h₀,sub_zero] at h₁
    have h₁ : IntervalIntegrable D volume a t := (hD.mono sub).intervalIntegrable_of_Icc ht.1
    have h₂ : IntervalIntegrable (fun y => f y * ‖A y‖) volume a t := (hf.mul hA.norm).intervalIntegrable a t
    rw [feq t ⟨ht.1,ht.2.trans hx.2⟩,← he]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    calc
      _ ≤ ∫ y in a..t, B * D y + f y * ‖A y‖ := by
        refine intervalIntegral.integral_mono_on ht.1 hd.norm ((h₁.const_mul B).add h₂) ?_
        intro y hy
        rw [feq y (sub hy),show Z y * R y - W y * A y =
          Z y * (R y - A y) + (Z y - W y) * A y by rw [mul_sub,sub_mul]; abel]
        exact (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (hB y (sub hy)) (norm_nonneg _))) (norm_mul_le _ _))
      _ ≤ _ := by
        rw [intervalIntegral.integral_add (h₁.const_mul B) h₂,intervalIntegral.integral_const_mul]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval
          le_rfl ht.1 (ht.2.trans hx.2) (Eventually.of_forall fun _ => norm_nonneg _) hI) hB') _
  have h := spatial_gronwall hx.1 hf hA.norm (fun _ _ => norm_nonneg _) hi
  rw [feq x hx] at h
  have hnonneg : 0 ≤ (∫ y in a..b, D y) :=
    intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _)
  refine h.trans ?_
  calc
    _ ≤ B * (∫ y in a..b, D y) * exp (K*m) := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (principal_norm_integral hQ hn hm hR hx)) (mul_nonneg hB' hnonneg)
    _ = _ := by unfold D A; ring

/-- The admissible group mass and bound are independent of the density profile,
the group width, and the number of leaves. -/
theorem principal_state_control (P : GasMatrix) {r : ℝ} (hr : 0 < r) (hK : 0 < K) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {γ ε p v S m a b : ℝ} {Q : ℝ → ℝ}
      {Z R : ℝ → GasMatrix}, Continuous Q → (∀ y ∈ Icc a b, 0 ≤ Q y) →
      (∫ y in a..b, Q y) = m → m ≤ δ → ‖shockField γ ε m‖ ≤ K →
      ContinuousOn R (Icc a b) → (∀ y ∈ Icc a b, HasDerivAt Z (Z y * R y) y) →
      Z a = gasMatrix γ p v S → (∀ y ∈ Icc a b, ‖Z y-P‖ ≤ r/2) →
      ∀ x ∈ Icc a b, let W := principalCurve γ ε p v S m (∫ y in a..x, Q y)
      ‖W-P‖ ≤ r ∧ ‖Z x-W‖ ≤ C*(∫ y in a..b, ‖R y - Q y • shockField γ ε m‖) := by
  let B := ‖P‖ + r
  have hB : 0 < B := by unfold B; positivity
  let C := B * exp 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨min (1/K) (r/2/(C*K)),C,by positivity,hC,?_⟩
  intro γ ε p v S m a b Q Z R hQ hn hm hδ hR hc hz ha hnear x hx W
  have hr' := hnear a (left_mem_Icc.mpr (hx.1.trans hx.2))
  have hb (y : ℝ) (hy : y ∈ Icc a b) : ‖Z y‖ ≤ B := by
    unfold B
    linarith [norm_sub_norm_le (Z y) P,hnear y hy]
  have hb' := hb a (left_mem_Icc.mpr (hx.1.trans hx.2))
  rw [ha] at hr' hb'
  have hs : K*m ≤ 1 := (le_div_iff₀' hK).mp ((le_min_iff.mp hδ).1)
  have ht : C*(K*m) ≤ r/2 := by
    rw [← mul_assoc]
    exact (le_div_iff₀' (mul_pos hC hK)).mp ((le_min_iff.mp hδ).2)
  refine ⟨principal_curve_near hQ hn hm hR hb' hr' hs ht hx,?_⟩
  exact (principal_state_gap hQ hn hm hR hc hz ha hb hx).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hs) hB.le)
      (intervalIntegral.integral_nonneg (hx.1.trans hx.2) (fun _ _ => norm_nonneg _)))

end Glass
