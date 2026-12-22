import Paper.Sections.StripParts

/-! Compactly supported C¹ tests on the strip. We use the maximum
of the function bound and the operator norm bound on its derivative. -/
open Set MeasureTheory Filter
namespace Glass
variable {L T : ℝ} {φ : Test}

def UnitTest (L T : ℝ) (φ : Test) :=
  IsTestC1 L T φ ∧ (∀ z, |φ z| ≤ 1) ∧ ∀ z, ‖fderiv ℝ φ z‖ ≤ 1

theorem unit_test_scale (hp : IsTestC1 L T φ) :
    ∃ B : ℝ, 0 < B ∧ UnitTest L T (B⁻¹ • φ) := by
  obtain ⟨a,ha⟩ := hp.2.1.exists_bound_of_continuous hp.1.continuous
  obtain ⟨b,hb⟩ := (hp.2.1.fderiv ℝ).exists_bound_of_continuous (hp.1.continuous_fderiv one_ne_zero)
  let B := max 1 (max a b)
  have hB : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hs : tsupport (B⁻¹ • φ) ⊆ tsupport φ :=
    tsupport_smul_subset_right (fun _ => B⁻¹) φ
  refine ⟨B,hB,⟨hp.1.const_smul B⁻¹,
    hp.2.1.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans hp.2.2⟩,?_,?_⟩
  · intro z
    rw [← Real.norm_eq_abs,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ B⁻¹),
      inv_mul_le_iff₀ hB,mul_one]
    exact (ha z).trans ((le_max_left a b).trans (le_max_right _ _))
  · intro z
    rw [fderiv_const_smul_field,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ B⁻¹),
      inv_mul_le_iff₀ hB,mul_one]
    exact (hb z).trans ((le_max_right a b).trans (le_max_right _ _))

theorem test_from_unit (L T : ℝ) :
    ∃ d : Test → ℝ, (∀ φ, 0 < d φ) ∧ ∀ (f : Test) (A : ℝ),
    (∀ φ, UnitTest L T φ → |∫ z in strip L T, f z * φ z| ≤ A) →
    ∀ φ, IsTestC1 L T φ → |∫ z in strip L T, f z * φ z| ≤ d φ * A ∧
      ∀ z, |φ z| ≤ d φ := by
  have h (φ : Test) : ∃ B : ℝ, 0 < B ∧ (IsTestC1 L T φ → UnitTest L T (B⁻¹ • φ)) := by
    by_cases hp : IsTestC1 L T φ
    · obtain ⟨B,hB,hu⟩ := unit_test_scale hp
      exact ⟨B,hB,fun _ => hu⟩
    · exact ⟨1,one_pos,fun h => (hp h).elim⟩
  choose d hd hu using h
  refine ⟨d,hd,?_⟩
  intro f A hf φ hp
  have hpos := hd φ
  have ht := hu φ hp
  have he : (∫ z in strip L T, f z * ((d φ)⁻¹ • φ z)) =
      (d φ)⁻¹ * ∫ z in strip L T, f z * φ z := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => mul_left_comm _ _ _
  have hi := hf _ ht
  simp only [Pi.smul_apply] at hi
  rw [he,abs_mul,abs_of_pos (inv_pos.mpr hpos),inv_mul_le_iff₀ hpos] at hi
  refine ⟨hi,fun z => ?_⟩
  have hz := ht.2.1 z
  rwa [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hpos),inv_mul_le_iff₀ hpos,
    mul_one] at hz

end Glass
