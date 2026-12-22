import Paper.Sections.LeafShape
import Paper.Sections.AcousticWeight

/-! §8.3. Intervening mass on consecutive envelope edges. A label
whose envelope is contained in the interval contributes its full mass. -/
noncomputable section
open Set MeasureTheory
namespace Glass

variable {ι : Type*} [Fintype ι] {a d r γ V : ℝ} {φ : ℝ → ℝ}
    {M Y : ι → ℝ} {q : ι → ℝ → ℝ}

theorem leaf_density_integral (hφ : IsLeafKernel φ) (hr : 0 < r)
    {m y : ℝ} (hm : 0 ≤ m) :
    let f := fun x => m * leafShape φ r (x-y)
    Integrable f ∧ (∀ x, 0 ≤ f x) ∧ (∫ x, f x) = m := by
  obtain ⟨_,hn,_,hi,hu⟩ := leafShape_translate hφ hr y
  refine ⟨hi.const_mul m,fun x => mul_nonneg hm (hn x),?_⟩
  rw [integral_const_mul,hu,mul_one]

theorem leaf_enclosed (hφ : IsLeafKernel φ) (hr : 0 < r) {y : ℝ}
    (hl : a ≤ y-r) (hu : y+r ≤ d) (m : ℝ) :
    (∫ x in a..d, m * leafShape φ r (x-y)) = m := by
  obtain ⟨_,_,hs,_,hi⟩ := leafShape_translate hφ hr y
  have hz (x) (hx : x ∉ Ioo a d) : leafShape φ r (x-y) = 0 := by
    by_contra he
    have hs' := hs (subset_tsupport (fun z => leafShape φ r (z-y)) he)
    exact hx ⟨hl.trans_lt hs'.1,hs'.2.trans_le hu⟩
  rw [intervalIntegral.integral_of_le (by linarith : a ≤ d),integral_Ioc_eq_integral_Ioo,
    integral_const_mul,setIntegral_eq_integral_of_forall_compl_eq_zero hz,hi,mul_one]

theorem envelope_mass (hφ : IsLeafKernel φ) (hr : 0 < r) (had : a ≤ d)
    (hm : ∀ i, 0 ≤ M i) (hq : ∀ i x, q i x = M i * leafShape φ r (x-Y i))
    (I : Finset ι) (henv : ∀ i ∈ I, a ≤ Y i-r ∧ Y i+r ≤ d) :
    ∑ i ∈ I, M i ≤ ∑ i, ∫ x in a..d, q i x := by
  have he : ∑ i ∈ I, M i = ∑ i ∈ I, ∫ x in a..d, q i x := by
    apply Finset.sum_congr rfl
    intro i hi
    simp_rw [hq]
    exact (leaf_enclosed hφ hr (henv i hi).1 (henv i hi).2 (M i)).symm
  rw [he]
  refine Finset.sum_le_sum_of_subset_of_nonneg I.subset_univ (fun i _ _ => ?_)
  apply intervalIntegral.integral_nonneg_of_forall had
  intro x
  rw [hq]
  exact mul_nonneg (hm i) (leafShape_nonneg hφ hr _)

/-- Arbitrary integration sets are allowed. Radii can vary by label. -/
theorem transverse_mass (hφ : IsLeafKernel φ) {ρ : ι → ℝ} (hr : ∀ i, 0 < ρ i)
    (hm : ∀ i, 0 ≤ M i) (hq : ∀ i x, q i x = M i * leafShape φ (ρ i) (x-Y i))
    (ht : ∑ i, M i ≤ 2*V) (J : Set ℝ) :
    (∑ i, ∫ x in J, q i x) ≤ 2*V ∧ (∫ x in J, ∑ i, q i x) ≤ 2*V := by
  have h (i) : Integrable (q i) ∧ (∀ x, 0 ≤ q i x) ∧ (∫ x, q i x) = M i := by
    rw [show q i = _ from funext (hq i)]
    exact leaf_density_integral hφ (hr i) (hm i)
  rw [integral_finsetSum _ (fun i _ => (h i).1.integrableOn)]
  refine and_self_iff.mpr (le_trans (Finset.sum_le_sum (fun i _ => ?_)) ht)
  exact (setIntegral_le_integral (h i).1 (ae_of_all _ (h i).2.1)).trans_eq (h i).2.2

/-- The coefficient estimate applies to the full family, with the
unweighted masses of the enclosed subset on the lower-bound side. -/
theorem acoustic_envelope (hg : 1 < γ) (hφ : IsLeafKernel φ) (hr : 0 < r) (had : a ≤ d)
    (hm : ∀ i, 0 ≤ M i) (hq : ∀ i x, q i x = M i * leafShape φ r (x-Y i))
    (I : Finset ι) (henv : ∀ i ∈ I, a ≤ Y i-r ∧ Y i+r ≤ d)
    {m : ι → ℝ} (hb : ∀ i, m i ∈ Icc (0:ℝ) (2*V)) (hs : 2*V ≤ 1/2) :
    (∑ i ∈ I, M i)/2 ≤ ∫ x in a..d, ∑ i, q i x * acousticWeight γ (m i) := by
  have h (i) : Integrable (q i) ∧ (∀ x, 0 ≤ q i x) ∧ (∫ x, q i x) = M i := by
    rw [show q i = _ from funext (hq i)]
    exact leaf_density_integral hφ hr (hm i)
  have hl := envelope_mass hφ hr had hm hq I henv
  simp_rw [intervalIntegral.integral_of_le had] at hl ⊢
  exact (div_le_div_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 2)).trans
    (acoustic_intervening (J := Ioc a d) hg hb hs (fun i => (h i).1)
      (fun i => (h i).2.1)).1

end Glass
