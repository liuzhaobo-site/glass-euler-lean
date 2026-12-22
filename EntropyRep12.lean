import LevelEstimate12
import DirGain12

/-! Representation of entropy production. No Riesz representation or
measure-valued entropy derivative is assumed. -/
noncomputable section
open Set MeasureTheory
namespace Glass.EntropyLocal12

variable {L T γ : ℝ} {F : Test → ℝ} {μ : Measure Plane} {φ : Test} {U : Path}

theorem PosTest.scale (h : PosTest L T F μ) (hp : IsTest L T φ) (n : ℕ) :
    IsTest L T (fun x => (n : ℝ)*φ x) ∧ F (fun x => (n:ℝ)*φ x) = (n:ℝ)*F φ := by
  have he : (∑ _i ∈ Finset.range n, φ) = (fun x => (n:ℝ)*φ x) := by
    ext x
    rw [Finset.sum_apply]
    simp
  have hd := h.sum (fun _ : ℕ => φ) (fun _ => hp) (Finset.range n)
  rw [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hd
  exact hd

theorem PosTest.nonneg_rep (h : PosTest L T F μ) (hp : IsTest L T φ)
    (hn : ∀ x, 0 ≤ φ x) : F φ = ∫ z, φ z ∂μ := by
  by_contra hne
  have hpos := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n,hn'⟩ := exists_nat_gt (3*(μ univ).toReal / |F φ - ∫ z, φ z ∂μ|)
  have he := h.bound (h.scale hp n).1 (fun x => mul_nonneg (Nat.cast_nonneg _) (hn x))
  rw [(h.scale hp n).2,integral_const_mul,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at he
  exact (not_le.mpr ((div_lt_iff₀ hpos).mp hn')) he

theorem PosTest.rep (h : PosTest L T F μ) (hp : IsTest L T φ) :
    F φ = ∫ z, φ z ∂μ := by
  have : IsFiniteMeasure μ := h.fin
  obtain ⟨θ,hθ,hθ₀,hθ₁⟩ := cutoff_test (show IsOpen (strip L T) from isOpen_Ioo.prod isOpen_Ioo)
    hp.2.1 hp.2.2 (Subset.refl _)
  obtain ⟨M,hM⟩ := hp.2.1.exists_bound_of_continuous hp.1.continuous
  obtain ⟨n,hn⟩ := exists_nat_gt M
  let k : Test := fun x => (n:ℝ)*θ x
  have hk : IsTest L T k := (h.scale hθ.1 n).1
  have hn' (z) : 0 ≤ k z := mul_nonneg (Nat.cast_nonneg n) (hθ₀ z)
  have hpos (z) : 0 ≤ (φ+k) z := by
    rw [Pi.add_apply]
    by_cases hz : z ∈ tsupport φ
    · have he := hM z
      rw [Real.norm_eq_abs] at he
      unfold k
      rw [hθ₁ z hz,mul_one]
      linarith only [neg_le_abs (φ z),hn,he]
    rw [image_eq_zero_of_notMem_tsupport hz,zero_add]
    exact hn' z
  have he := h.nonneg_rep (test_plus hp hk) hpos
  simp only [h.add _ _ hp hk,h.nonneg_rep hk hn',Pi.add_apply] at he
  rw [integral_add (hp.1.continuous.integrable_of_hasCompactSupport hp.2.1)
    (hk.1.continuous.integrable_of_hasCompactSupport hk.2.1)] at he
  exact add_right_cancel he

theorem entropy_rep (hg : 1 < γ) (hu : Admissible γ L T U)
    (hm : VariationMeasure L T (entField γ U) (1,0) μ)
    (hp : IsTest L T φ) :
    (∫ z, φ z ∂μ) =
      -(∫ z in strip L T, entropy γ (U z.1 z.2) * fderiv ℝ φ z (1,0)) := by
  have he : IntegrableOn (entField γ U) (strip L T) := by
    unfold entField
    simpa only [mul_one] using strip_integrable hu (entropy_measurable γ)
      (entropy_smooth hg).continuousOn (continuous_const (y := (1:ℝ)))
  have h : PosTest L T (derivTest L T (entField γ U) (1,0)) μ :=
    ⟨derivTest_add he _,fun _ hφ hn => neg_nonneg.mpr (entropy_distribution hg hu hφ hn),
      hm.1,hm.2.2⟩
  exact (h.rep hp).symm

end Glass.EntropyLocal12
