import Paper.Sections.Speed
import Paper.Sections.Bootstrap

/-! §8.2, per-unit input rates in the proof of (8.4). The pointwise
bound by the two transverse densities is a separate allocation estimate. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal
namespace Glass
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {H V C : ℝ} {K : ℝ≥0} {i j j₂ : SpeedBand} {Y φ a : ℝ → ℝ}

def shapeAverage (Y φ : ℝ → ℝ) (Q : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, φ (x - Y t) * Q t x

theorem average_transverse (hne : i ≠ j) {X m ψ : ι → ℝ → ℝ}
    {M : ι → ℝ} {A : ι → ℝ≥0} (hH : 0 ≤ H)
    (hY : LipschitzOnWith K Y (Icc 0 H)) (hv : InSpeedBand H i Y)
    (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ x, 0 ≤ φ x) (hp : (∫ x, φ x) = 1)
    (hX : ∀ l, LipschitzOnWith (A l) (X l) (Icc 0 H))
    (hu : ∀ l, InSpeedBand H j (X l))
    (hc' : ∀ l, Continuous (ψ l)) (hn' : ∀ l x, 0 ≤ ψ l x)
    (hp' : ∀ l, (∫ x, ψ l x) = 1)
    (hm : ∀ l, ContinuousOn (m l) (Icc 0 H)) (hM : ∀ l, 0 ≤ M l)
    (hb : ∀ l, ∀ t ∈ Icc 0 H, m l t ∈ Icc 0 (M l)) (hV : ∑ l, M l ≤ 2*V) :
    IntegrableOn (shapeAverage Y φ (bandDensity X m ψ)) (Icc 0 H) ∧
    (∫ t in Icc 0 H, shapeAverage Y φ (bandDensity X m ψ) t) ≤ 4*V := by
  have hQ := bandDensity_continuous (fun l => (hX l).continuousOn) hm hc'
  have hQn : ∀ t ∈ Icc 0 H, ∀ x, 0 ≤ bandDensity X m ψ t x :=
    fun t ht x => Finset.sum_nonneg fun l _ => mul_nonneg (hb l t ht).1 (hn' l _)
  have htrans := transverse_from_bands hne hH hY hv hX hu hc' hn' hp' hm hM
    (fun l t ht => (hb l t ht).2) hV
  have h := interaction_one (m := fun _ => 1) hY.continuousOn continuousOn_const
    zero_le_one (fun _ _ => le_rfl) hc hk hn hp hQ hQn htrans
  simpa only [one_mul, shapeAverage] using! h

theorem rate_of_two_averages {f g : ℝ → ℝ} (hC : 0 ≤ C)
    (hf : IntegrableOn f (Icc 0 H) ∧ (∫ t in Icc 0 H, f t) ≤ 4*V)
    (hg : IntegrableOn g (Icc 0 H) ∧ (∫ t in Icc 0 H, g t) ≤ 4*V)
    (ha : AEStronglyMeasurable a (volume.restrict (Icc 0 H)))
    (hbound : ∀ᵐ t ∂volume.restrict (Icc 0 H), |a t| ≤ C * (f t + g t)) :
    IntegrableOn a (Icc 0 H) ∧ (∫ t in Icc 0 H, |a t|) ≤ 8*C*V := by
  have hfg := (hf.1.add hg.1).const_mul C
  have hi : IntegrableOn a (Icc 0 H) :=
    hfg.mono' ha (by simpa only [Real.norm_eq_abs, Pi.add_apply] using hbound)
  refine ⟨hi, (integral_mono_ae hi.abs hfg hbound).trans ?_⟩
  simp only [integral_const_mul, Pi.add_apply, integral_add hf.1 hg.1]
  exact (mul_le_mul_of_nonneg_left (add_le_add hf.2 hg.2) hC).trans_eq (by ring)

/-- Two arbitrary finite transverse families. No a priori integrability of the
rate is needed beyond measurability. The estimate applies to the multiplicative
rate, not to the birth and charge terms in the mass equations. -/
theorem rate_from_bands (hij : i ≠ j) (hik : i ≠ j₂)
    {X m ψ : ι → ℝ → ℝ} {Z p χ : κ → ℝ → ℝ}
    {M : ι → ℝ} {P : κ → ℝ} {A : ι → ℝ≥0} {B : κ → ℝ≥0}
    (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hY : LipschitzOnWith K Y (Icc 0 H)) (hv : InSpeedBand H i Y)
    (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ x, 0 ≤ φ x) (hp : (∫ x, φ x) = 1)
    (hX : ∀ l, LipschitzOnWith (A l) (X l) (Icc 0 H))
    (hu : ∀ l, InSpeedBand H j (X l))
    (hc' : ∀ l, Continuous (ψ l)) (hn' : ∀ l x, 0 ≤ ψ l x)
    (hp' : ∀ l, (∫ x, ψ l x) = 1)
    (hm : ∀ l, ContinuousOn (m l) (Icc 0 H)) (hM : ∀ l, 0 ≤ M l)
    (hb : ∀ l, ∀ t ∈ Icc 0 H, m l t ∈ Icc 0 (M l)) (hV : ∑ l, M l ≤ 2*V)
    (hZ : ∀ l, LipschitzOnWith (B l) (Z l) (Icc 0 H))
    (hw : ∀ l, InSpeedBand H j₂ (Z l))
    (hχ : ∀ l, Continuous (χ l)) (hnχ : ∀ l x, 0 ≤ χ l x)
    (hpχ : ∀ l, (∫ x, χ l x) = 1)
    (hpcont : ∀ l, ContinuousOn (p l) (Icc 0 H)) (hP : ∀ l, 0 ≤ P l)
    (hpbound : ∀ l, ∀ t ∈ Icc 0 H, p l t ∈ Icc 0 (P l)) (hV' : ∑ l, P l ≤ 2*V)
    (ha : AEStronglyMeasurable a (volume.restrict (Icc 0 H)))
    (hbound : ∀ᵐ t ∂volume.restrict (Icc 0 H), |a t| ≤ C *
      (shapeAverage Y φ (bandDensity X m ψ) t + shapeAverage Y φ (bandDensity Z p χ) t)) :
    IntegrableOn a (Icc 0 H) ∧ (∫ t in Icc 0 H, |a t|) ≤ 8*C*V :=
  rate_of_two_averages hC
    (average_transverse hij hH hY hv hc hk hn hp hX hu hc' hn' hp' hm hM hb hV)
    (average_transverse hik hH hY hv hc hk hn hp hZ hw hχ hnχ hpχ hpcont hP hpbound hV')
    ha hbound

/-- Restrict the rate bound to an arbitrary ordered time interval, in the
interval-integral form used for scalar variation of constants. -/
theorem rate_on_subinterval {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ H)
    (h : IntegrableOn a (Icc 0 H) ∧ (∫ y in Icc 0 H, |a y|) ≤ 8*C*V) :
    IntervalIntegrable a volume s t ∧ (∫ y in s..t, |a y|) ≤ 8*C*V := by
  have hH := hs.trans (hst.trans ht)
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hH).mpr h.1
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
    (h.1.mono_set (Icc_subset_Icc hs ht)), ?_⟩
  have hmono := intervalIntegral.integral_mono_interval hs hst ht
    (Filter.Eventually.of_forall fun y => abs_nonneg (a y)) hi.abs
  rw [intervalIntegral.integral_of_le hH, ← integral_Icc_eq_integral_Ioc] at hmono
  exact hmono.trans h.2

/-- The upper estimate covers leaves subject to nonpositive charges. The lower
estimate applies under the reverse differential inequality, in particular to
uncharged leaves whose balances obey the multiplicative equation. -/
theorem mass_factors_of_rate {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ H)
    (h : IntegrableOn a (Icc 0 H) ∧ (∫ y in Icc 0 H, |a y|) ≤ 8*C*V) :
    (∀ x ∈ Icc s t, Real.exp (∫ y in x..t, a y) ∈
      Icc (Real.exp (-(8*C*V))) (Real.exp (8*C*V))) ∧
    ∀ w : ℝ → ℝ, AbsolutelyContinuousOnInterval w s t → 0 ≤ w s →
      ((∀ᵐ x ∂volume.restrict (Icc s t), deriv w x ≤ a x * w x) →
        w t ≤ Real.exp (8*C*V) * w s) ∧
      ((∀ᵐ x ∂volume.restrict (Icc s t), a x * w x ≤ deriv w x) →
        Real.exp (-(8*C*V)) * w s ≤ w t) := by
  obtain ⟨hr,hb⟩ := rate_on_subinterval hs hst ht h
  refine ⟨birth_factors hr hb, fun w hw h₀ => ⟨?_, ?_⟩⟩
  · exact fun hd => principal_mass_upper hst hw h₀ hr hb
      ((ae_restrict_iff' measurableSet_Icc).mp hd)
  · exact fun hd => principal_mass_lower hst hw h₀ hr hb
      ((ae_restrict_iff' measurableSet_Icc).mp hd)

/-- All factors of (8.4) from the two transverse families and the pointwise
allocation estimate. The two implications are independent. -/
theorem mass_factors_from_bands {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ H)
     (hij : i ≠ j) (hik : i ≠ j₂)
    {X m ψ : ι → ℝ → ℝ} {Z p χ : κ → ℝ → ℝ}
    {M : ι → ℝ} {P : κ → ℝ} {A : ι → ℝ≥0} {B : κ → ℝ≥0}
    (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hY : LipschitzOnWith K Y (Icc 0 H)) (hv : InSpeedBand H i Y)
    (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ x, 0 ≤ φ x) (hp : (∫ x, φ x) = 1)
    (hX : ∀ l, LipschitzOnWith (A l) (X l) (Icc 0 H))
    (hu : ∀ l, InSpeedBand H j (X l))
    (hc' : ∀ l, Continuous (ψ l)) (hn' : ∀ l x, 0 ≤ ψ l x)
    (hp' : ∀ l, (∫ x, ψ l x) = 1)
    (hm : ∀ l, ContinuousOn (m l) (Icc 0 H)) (hM : ∀ l, 0 ≤ M l)
    (hb : ∀ l, ∀ t ∈ Icc 0 H, m l t ∈ Icc 0 (M l)) (hV : ∑ l, M l ≤ 2*V)
    (hZ : ∀ l, LipschitzOnWith (B l) (Z l) (Icc 0 H))
    (hw : ∀ l, InSpeedBand H j₂ (Z l))
    (hχ : ∀ l, Continuous (χ l)) (hnχ : ∀ l x, 0 ≤ χ l x)
    (hpχ : ∀ l, (∫ x, χ l x) = 1)
    (hpcont : ∀ l, ContinuousOn (p l) (Icc 0 H)) (hP : ∀ l, 0 ≤ P l)
    (hpbound : ∀ l, ∀ t ∈ Icc 0 H, p l t ∈ Icc 0 (P l)) (hV' : ∑ l, P l ≤ 2*V)
    (ha : AEStronglyMeasurable a (volume.restrict (Icc 0 H)))
    (hbound : ∀ᵐ t ∂volume.restrict (Icc 0 H), |a t| ≤ C *
      (shapeAverage Y φ (bandDensity X m ψ) t + shapeAverage Y φ (bandDensity Z p χ) t)) :
    (∀ x ∈ Icc s t, Real.exp (∫ y in x..t, a y) ∈
      Icc (Real.exp (-(8*C*V))) (Real.exp (8*C*V))) ∧
    ∀ w : ℝ → ℝ, AbsolutelyContinuousOnInterval w s t → 0 ≤ w s →
      ((∀ᵐ x ∂volume.restrict (Icc s t), deriv w x ≤ a x * w x) →
        w t ≤ Real.exp (8*C*V) * w s) ∧
      ((∀ᵐ x ∂volume.restrict (Icc s t), a x * w x ≤ deriv w x) →
        Real.exp (-(8*C*V)) * w s ≤ w t) :=
  mass_factors_of_rate hs hst ht (rate_from_bands hij hik hH hC hY hv hc hk hn hp
    hX hu hc' hn' hp' hm hM hb hV hZ hw hχ hnχ hpχ hpcont hP hpbound hV' ha hbound)

/-- Ordinary births are multiplied by the factors bounded above, even at the
endpoints of the interval. -/
theorem ordinary_mass_of_rate {s t : ℝ} {w b : ℝ → ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ H)
    (h : IntegrableOn a (Icc 0 H) ∧ (∫ y in Icc 0 H, |a y|) ≤ 8*C*V)
    (hw : AbsolutelyContinuousOnInterval w s t)
    (he : ∀ᵐ x ∂volume.restrict (Icc s t), deriv w x = a x * w x + b x) :
    w t = Real.exp (∫ y in s..t, a y) * w s +
      ∫ x in s..t, Real.exp (∫ y in x..t, a y) * b x ∧
    ∀ x ∈ Icc s t, Real.exp (∫ y in x..t, a y) ∈
      Icc (Real.exp (-(8*C*V))) (Real.exp (8*C*V)) := by
  refine ⟨mass_variation hw (rate_on_subinterval hs hst ht h).1 ?_,
    (mass_factors_of_rate hs hst ht h).1⟩
  rw [uIcc_of_le hst]
  exact (ae_restrict_iff' measurableSet_Icc).mp he

end Glass
