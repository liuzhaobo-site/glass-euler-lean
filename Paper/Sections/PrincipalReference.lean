import Paper.Sections.PrincipalFreeze

/-! §9.3. Compare a finite family of weighted fluxes with their common
reference. Only the integral of the full reference family needs to cancel. -/
open MeasureTheory Set
namespace Glass

theorem principal_reference {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b C η : ℝ} {I : Finset ι} {q : ι → ℝ → ℝ} {φ : ℝ → ℝ}
    {A : ι → ℝ → E} {A₀ : ℝ → E} {D : ι → ℝ}
    (hab : a ≤ b) (hq : ∀ i ∈ I, Continuous (q i))
    (hn : ∀ x ∈ Icc a b, ∀ i ∈ I, 0 ≤ q i x)
    (hφ : ContinuousOn φ (Icc a b)) (hf : ∀ x ∈ Icc a b, |φ x| ≤ 1)
    (hA : ∀ i ∈ I, ContinuousOn (A i) (Icc a b)) (h₀ : ContinuousOn A₀ (Icc a b))
    (hd : ∀ x ∈ Icc a b, ∀ i ∈ I, ‖A i x - A₀ x‖ ≤ C * D i)
    (hr : ‖∫ x in a..b, ((∑ i ∈ I, q i x) * φ x) • A₀ x‖ ≤ η) :
    ‖∫ x in a..b, ∑ i ∈ I, (q i x * φ x) • A i x‖ ≤
      η + C * (∫ x in a..b, ∑ i ∈ I, q i x * D i) := by
  let f := fun x => ∑ i ∈ I, (q i x * φ x) • A i x
  let g := fun x => ((∑ i ∈ I, q i x) * φ x) • A₀ x
  let h := fun x => ∑ i ∈ I, q i x * D i
  have hi : IntervalIntegrable f volume a b :=
    (continuousOn_finsetSum I fun i hi =>
      ((hq i hi).continuousOn.mul hφ).smul (hA i hi)).intervalIntegrable_of_Icc hab
  have hj : IntervalIntegrable g volume a b :=
    (((continuous_finsetSum I hq).continuousOn.mul hφ).smul h₀).intervalIntegrable_of_Icc hab
  have hk : IntervalIntegrable h volume a b :=
    (continuous_finsetSum I fun i hi => (hq i hi).mul continuous_const).intervalIntegrable a b
  have hu : ‖∫ x in a..b, f x - g x‖ ≤ C * ∫ x in a..b, h x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ ?_) (hk.const_mul C)
    intro x hx
    have hx' := Ioc_subset_Icc_self hx
    unfold f g h
    rw [Finset.sum_mul,Finset.sum_smul,← Finset.sum_sub_distrib,Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hq' := hn x hx' i hi
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hq']
    exact (mul_le_mul (mul_le_of_le_one_right hq' (hf x hx')) (hd x hx' i hi)
      (norm_nonneg _) hq').trans_eq (by ring)
  rw [intervalIntegral.integral_sub hi hj] at hu
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hu hr).trans_eq (add_comm _ _))

end Glass
