import Paper.Sections.PrincipalStateGap

/-! §9.3. Integrate the state discrepancy against the group density.
The transverse cost retains the full group mass factor. -/
open MeasureTheory Set
namespace Glass

private theorem principal_combine {d m K B T E : ℝ}
    (hd : 0 ≤ d) (hm : 0 ≤ m) (hm' : m ≤ 1) (hK : 0 < K) (hB : 0 < B)
    (hT : 0 ≤ T) (hE : 0 ≤ E) :
    d*m + (m*(K*(B*T + E)) + E) ≤
      (1 + K + K*B) * (d*m + m*T + E) := by
  have he := mul_le_mul_of_nonneg_right hm' (mul_nonneg hK.le hE)
  linarith only [he,show 0 ≤ (K+K*B)*(d*m) from by positivity,
    show 0 ≤ (1+K)*(m*T) from by positivity,show 0 ≤ K*B*E from by positivity]

theorem principal_error {a b m d K B : ℝ} {ι : Type*} (I : Finset ι)
    (q : ι → ℝ → ℝ) (D : ι → ℝ) (τ A E : ℝ → ℝ) (hab : a ≤ b)
    (hd : 0 ≤ d) (hK : 0 < K) (hB : 0 < B) (hm' : m ≤ 1)
    (hq : ∀ i ∈ I, Continuous (q i)) (hn : ∀ x ∈ Icc a b, ∀ i ∈ I, 0 ≤ q i x)
    (hD : ∀ i ∈ I, 0 ≤ D i) (hτ : ContinuousOn τ (Icc a b))
    (ht : ∀ x ∈ Icc a b, 0 ≤ τ x) (hA : ContinuousOn A (Icc a b))
    (hE : ContinuousOn E (Icc a b))
    (hb : ∀ x ∈ Icc a b, E x ≤ B * τ x + ∑ i ∈ I, q i x * D i)
    (hs : ∀ x ∈ Icc a b, A x ≤ K * (∫ y in a..b, E y)) :
    let Q := fun x => ∑ i ∈ I, q i x
    (∫ x in a..b, Q x) = m →
    d*m + (∫ x in a..b, Q x * A x + ∑ i ∈ I, q i x * D i) ≤
      (1 + K + K*B) * (d*m + m*(∫ x in a..b, τ x) +
        ∑ i ∈ I, (∫ x in a..b, q i x) * D i) := by
  intro Q hm
  let f := fun x => ∑ i ∈ I, q i x * D i
  have hf : IntervalIntegrable f volume a b :=
    (continuous_finsetSum I fun i hi => (hq i hi).mul continuous_const).intervalIntegrable a b
  have hQ : Continuous Q := continuous_finsetSum I hq
  have hq' (x) (hx : x ∈ Icc a b) : 0 ≤ Q x := Finset.sum_nonneg (hn x hx)
  have h₀ : 0 ≤ m := hm ▸ intervalIntegral.integral_nonneg hab hq'
  have h₁ : 0 ≤ (∫ x in a..b, f x) :=
    intervalIntegral.integral_nonneg hab fun x hx => Finset.sum_nonneg fun i hi =>
      mul_nonneg (hn x hx i hi) (hD i hi)
  have he : (∫ x in a..b, E x) ≤ B * (∫ x in a..b, τ x) + ∫ x in a..b, f x := by
    have hi : IntervalIntegrable τ volume a b := hτ.intervalIntegrable_of_Icc hab
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add (hi.const_mul B) hf]
    exact intervalIntegral.integral_mono_on hab (hE.intervalIntegrable_of_Icc hab)
      ((hi.const_mul B).add hf) hb
  have hi : IntervalIntegrable (fun x => Q x * A x) volume a b :=
    (hQ.continuousOn.mul hA).intervalIntegrable_of_Icc hab
  have hl : (∫ x in a..b, Q x * A x) ≤ m * (K * (B * (∫ x in a..b, τ x) +
      ∫ x in a..b, f x)) := by
    conv_rhs => rw [← hm,← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_mono_on hab hi ((hQ.intervalIntegrable a b).mul_const _)
      (fun x hx => mul_le_mul_of_nonneg_left ((hs x hx).trans
        (mul_le_mul_of_nonneg_left he hK.le)) (hq' x hx))
  have hsum : (∫ x in a..b, f x) = ∑ i ∈ I, (∫ x in a..b, q i x) * D i := by
    unfold f
    rw [intervalIntegral.integral_finsetSum (f := fun i t => q i t * D i)
      (fun i hi => ((hq i hi).intervalIntegrable a b).mul_const _)]
    simp_rw [intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_add hi hf,← hsum]
  exact (add_le_add_right (add_le_add_left hl _) _).trans
    (principal_combine hd h₀ hm' hK hB (intervalIntegral.integral_nonneg hab ht) h₁)

end Glass
