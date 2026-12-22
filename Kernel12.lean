import Paper.Sections.LeafShape

/-!
§§7.4, 9.3 and 9.6, equation numbers of the 12-page PDF.
Choose a kernel satisfying both the stated integral condition and
the pointwise condition needed for the stationary cells and cut weights.
-/
noncomputable section
open Set MeasureTheory Metric

namespace Glass.Kernel12

variable {φ : ℝ → ℝ} {ω x y Λ W C D : ℝ}
variable {ι : Type*}

theorem core_mass (h : IsLeafKernel φ) :
    5/8 ≤ ∫ x in Icc (-5/8 : ℝ) (5/8), φ x := by
  have hs : IntegrableOn φ (Icc (-5/8 : ℝ) (5/8)) :=
    h.smooth.continuous.continuousOn.integrableOn_Icc
  have hhalf : IntegrableOn (fun _ : ℝ => (1/2 : ℝ)) (Icc (-5/8 : ℝ) (5/8)) :=
    continuous_const.continuousOn.integrableOn_Icc
  refine le_trans (le_of_eq ?_) (setIntegral_mono_on hhalf hs measurableSet_Icc h.lower)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

theorem kernel_exists :
    ∃ φ : ℝ → ℝ, IsLeafKernel φ ∧ Integrable φ ∧
      (1/2 ≤ ∫ x in Icc (-5/8 : ℝ) (5/8), φ x) ∧
      (∀ x : ℝ, |x| ≤ 5/8 → 1/2 ≤ φ x) := by
  obtain ⟨φ,h⟩ := exists_leaf_kernel
  have hcompact : HasCompactSupport φ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      (h.support.trans Ioo_subset_Icc_self)
  refine ⟨φ,h,h.smooth.continuous.integrable_of_hasCompactSupport hcompact,
    le_trans (by norm_num) (core_mass h),?_⟩
  intro x hx
  exact h.lower x ⟨by linarith [(abs_le.mp hx).1],(abs_le.mp hx).2⟩

/-- Equation (6.6) follows on a whole cell, including its boundary, once
the contact mass remaining in that cell is at least four times the base weight. -/
theorem contact_sum [Fintype ι] (h : IsLeafKernel φ) (hw : 0 < ω)
    (m Y : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (i : ι)
    (hx : |x - Y i| ≤ ω/2) (hi : 4*W ≤ m i) :
    W / ω ≤ ∑ j, m j * leafShape φ (2*ω) (x - Y j) := by
  have hs := leafShape_stationary h hw (show |x - Y i| ≤ ω by linarith)
  calc
    _ = (4*W) * (1/(4*ω)) := by field_simp
    _ ≤ m i * (1/(4*ω)) := mul_le_mul_of_nonneg_right hi (by positivity)
    _ ≤ m i * leafShape φ (2*ω) (x - Y i) := mul_le_mul_of_nonneg_left hs (hm i)
    _ ≤ _ := Finset.single_le_sum (f := fun j => m j * leafShape φ (2*ω) (x - Y j)) (fun j _ => mul_nonneg (hm j)
      (leafShape_nonneg h (by positivity) _)) (Finset.mem_univ i)

/-- A meeting within a half-cell plus an envelope offset ≤ ω/8
keeps the selected centre in the plateau of the kernel in (9.3). -/
theorem meeting_lower (h : IsLeafKernel φ) (hw : 0 < ω)
    {z : ℝ} (hx : |x-y| ≤ ω/2) (hz : |z-x| ≤ ω/8) :
    1/2 ≤ φ ((z-y)/ω) := by
  have hh : |z-y| ≤ 5*ω/8 := by
    linarith [abs_sub_le z x y]
  exact h.lower _ ⟨(le_div_iff₀ hw).mpr (by linarith [(abs_le.mp hh).1]),
    (div_le_iff₀ hw).mpr (by linarith [(abs_le.mp hh).2])⟩

/-- (8.6) and the fixed-time bound from (9.3) imply the second
inequality of (9.6). Each index is an unordered label pair.
The group sum is restricted to 's', a subset of all pairs 't'. -/
theorem cut_bound (h : IsLeafKernel φ) (hw : 0 < ω) (hl : 0 < Λ)
    (hc : 0 ≤ C) {s t : Finset ι} (hst : s ⊆ t)
    (A Y : ι → ℝ) (ha : ∀ i ∈ t, 0 ≤ A i)
    (hx : |x-y| ≤ ω/2) (hz : ∀ i ∈ s, |Y i-x| ≤ ω/8)
    (hd : |D| ≤ C * ∑ i ∈ s, A i)
    (hb : ω * (Λ^2 * ∑ i ∈ t, A i * φ ((Y i-y)/ω)) ≤ W) :
    ω * |D| ≤ 2*C*W / Λ^2 := by
  have hp : (∑ i ∈ s, A i) ≤ 2 * ∑ i ∈ t, A i * φ ((Y i-y)/ω) := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      hst (fun i hi _ => mul_nonneg (by norm_num) (mul_nonneg (ha i hi) (h.nonneg _))))
    intro i hi
    linarith only [mul_le_mul_of_nonneg_left (meeting_lower h hw hx (hz i hi)) (ha i (hst hi))]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ ω * (C * (2 * ∑ i ∈ t, A i * φ ((Y i-y)/ω))) * Λ^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hd.trans (mul_le_mul_of_nonneg_left hp hc)) hw.le) (sq_nonneg _)
    _ = 2*C * (ω * (Λ^2 * ∑ i ∈ t, A i * φ ((Y i-y)/ω))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

/-- The explicit θ^16 form used for the a,k row, valid for any norm,
including the matrix operator norm. -/
theorem cut_theta {F : Type*} [NormedAddCommGroup F] {B : F} {θ : ℝ}
    (h : IsLeafKernel φ) (hw : 0 < ω) (hθ : 0 < θ)
    (hc : 0 ≤ C) {s t : Finset ι} (hst : s ⊆ t)
    (A Y : ι → ℝ) (ha : ∀ i ∈ t, 0 ≤ A i)
    (hx : |x-y| ≤ ω/2) (hz : ∀ i ∈ s, |Y i-x| ≤ ω/8)
    (hd : ‖B‖ ≤ C * ∑ i ∈ s, A i)
    (hb : ω * (((θ^8)⁻¹)^2 * ∑ i ∈ t, A i * φ ((Y i-y)/ω)) ≤ W) :
    ω * ‖B‖ ≤ (2*C)*W*θ^16 := by
  have hD : |‖B‖| ≤ C * ∑ i ∈ s, A i := by rwa [abs_of_nonneg (norm_nonneg _)]
  have hcut := cut_bound h hw (Λ := (θ^8)⁻¹) (by positivity) hc hst A Y ha hx hz hD hb
  rwa [abs_of_nonneg (norm_nonneg _),inv_pow,div_inv_eq_mul,← pow_mul] at hcut
end Glass.Kernel12
#print axioms Glass.Kernel12.kernel_exists
#print axioms Glass.Kernel12.contact_sum
#print axioms Glass.Kernel12.cut_bound


#print axioms Glass.Kernel12.cut_theta
