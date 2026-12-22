import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Paper.Sections.SpatialTest
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! Positivity detected by compactly supported tests on the strip. The
ambient Borel measure need not be locally finite. In particular the
argument applies to Hausdorff length restricted to a jump set. -/
open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal
namespace Glass.JumpSign12
variable {L T : ℝ} {μ : Measure (ℝ × ℝ)}

private theorem compact_test {f : Test} (hf : Integrable f (μ))
    (h : ∀ ψ : Test, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ strip L T →
      (∀ x, 0 ≤ ψ x) → 0 ≤ ∫ x, f x * ψ x ∂μ)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hs : K ⊆ strip L T) :
    0 ≤ ∫ x in K, f x ∂μ := by
  obtain ⟨V, ho, hKV, hc⟩ := normal_exists_closure_subset hK.isClosed (isOpen_Ioo.prod isOpen_Ioo) hs
  obtain ⟨g, hd, hr, hsup, he⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) ho hK.isClosed hKV
  have hg (x : ℝ × ℝ) : g x ∈ Icc (0 : ℝ) 1 := hr (mem_range_self x)
  have hlim : Tendsto (fun n : ℕ => ∫ x, f x * g x ^ n ∂μ) atTop
      (𝓝 (∫ x in K, f x ∂μ)) := by
    rw [← integral_indicator hK.measurableSet]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) ?_ hf.norm ?_ ?_
    · exact fun n => hf.aestronglyMeasurable.mul (hd.continuous.pow n).aestronglyMeasurable
    · intro n
      filter_upwards with x
      rw [norm_mul, norm_pow, Real.norm_of_nonneg (hg x).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (hg x).1 (hg x).2)
    · filter_upwards with x
      by_cases hx : x ∈ K
      · simp [(he x).mp hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        have hl : g x < 1 := (hg x).2.lt_of_ne (mt (he x).mpr hx)
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (hg x).1 hl).const_mul (f x)
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hs' : tsupport (fun x => g x ^ n) ⊆ strip L T := by
    rw [tsupport, support_pow g hn.ne', hsup]
    exact hc
  exact h (fun x => g x ^ n) (hd.pow n)
    ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport _)
      (hs'.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)))
    hs' (fun x => pow_nonneg (hg x).1 n)


theorem positive_of_tests {f : Test} (hf : Integrable f μ)
    (hstrip : ∀ᵐ z ∂μ, z ∈ strip L T)
    (h : ∀ ψ : Test, IsTest L T ψ → (∀ z, 0 ≤ ψ z) → 0 ≤ ∫ z, f z * ψ z ∂μ) :
    ∀ᵐ z ∂μ, 0 ≤ f z := by
  let g := hf.aestronglyMeasurable.mk f
  have hg : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  suffices hg' : ∀ᵐ x ∂μ, 0 ≤ g x by
    filter_upwards [hg', he] with x hx hx' using hx' ▸ hx
  rw [ae_const_le_iff_forall_lt_measure_zero]
  intro b hb
  let S := {x | g x ≤ b}
  have hm : MeasurableSet S := measurableSet_le hg measurable_const
  have hfin : μ S < ⊤ := Integrable.measure_le_lt_top (hf.congr he) hb
  have : IsFiniteMeasure (μ.restrict S) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  by_contra hn
  have ht : MeasurableSet (strip L T) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hpos : 0 < (μ.restrict S) (S ∩ strip L T) := by
    rw [Measure.restrict_apply (hm.inter ht),
      inter_right_comm,inter_self,← Measure.restrict_apply hm,Measure.restrict_eq_self_of_ae_mem hstrip]
    exact pos_of_ne_zero hn
  obtain ⟨K,hs,hK,hν⟩ := (hm.inter ht).exists_lt_isCompact hpos
  have hneg : 0 ≤ᵐ[μ.restrict K] (fun x => -g x) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact neg_nonneg.mpr (le_trans (hs hx).1 hb.le)
  have hgt : 0 < ∫ x in K, -g x ∂μ := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae hneg (hf.congr he).neg.integrableOn).mpr
    have hKpos : 0 < μ K := hν.trans_le (Measure.restrict_le_self _)
    exact hKpos.trans_le (measure_mono fun x hx =>
      ⟨neg_ne_zero.mpr ((lt_of_le_of_lt (hs hx).1 hb).ne), hx⟩)
  rw [integral_neg, ← integral_congr_ae (ae_restrict_of_ae he)] at hgt
  exact (not_lt_of_ge (compact_test hf (fun φ hd hc hs => h φ ⟨hd,hc,hs⟩)
    hK (hs.trans inter_subset_right))) (neg_pos.mp hgt)

end Glass.JumpSign12
