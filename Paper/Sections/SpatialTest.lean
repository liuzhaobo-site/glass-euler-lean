import Paper.Defs.Euler
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Positivity from compactly supported smooth tests in the material interval. -/

open MeasureTheory Set Filter Function
open scoped Topology ContDiff
namespace Glass

/-- A smooth cutoff equal to one precisely on K has powers converging
to its indicator. Only strictly positive powers are used as tests. -/
private theorem compact_test {L : ℝ} {f : ℝ → ℝ} (hf : Integrable f (dx L))
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 L →
      (∀ x, 0 ≤ ψ x) → 0 ≤ ∫ x, f x * ψ x ∂dx L)
    {K : Set ℝ} (hK : IsCompact K) (hs : K ⊆ Ioo 0 L) :
    0 ≤ ∫ x in K, f x ∂dx L := by
  obtain ⟨V, ho, hKV, hc⟩ := normal_exists_closure_subset hK.isClosed isOpen_Ioo hs
  obtain ⟨g, hd, hr, hsup, he⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) ho hK.isClosed hKV
  have hg (x : ℝ) : g x ∈ Icc (0 : ℝ) 1 := hr (mem_range_self x)
  have hlim : Tendsto (fun n : ℕ => ∫ x, f x * g x ^ n ∂dx L) atTop
      (𝓝 (∫ x in K, f x ∂dx L)) := by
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
  have hs' : tsupport (fun x => g x ^ n) ⊆ Ioo 0 L := by
    rw [tsupport, support_pow g hn.ne', hsup]
    exact hc
  exact h (fun x => g x ^ n) (hd.pow n)
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hs'.trans Ioo_subset_Icc_self))
    hs' (fun x => pow_nonneg (hg x).1 n)

theorem spatial_test {L : ℝ} {f : ℝ → ℝ} (hf : Integrable f (dx L))
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 L →
      (∀ x, 0 ≤ ψ x) → 0 ≤ ∫ x, f x * ψ x ∂dx L) :
    ∀ᵐ x ∂dx L, 0 ≤ f x := by
  let g := hf.aestronglyMeasurable.mk f
  have hg : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : f =ᵐ[dx L] g := hf.aestronglyMeasurable.ae_eq_mk
  suffices hg' : ∀ᵐ x ∂dx L, 0 ≤ g x by
    filter_upwards [hg', he] with x hx hx' using hx' ▸ hx
  rw [ae_iff]
  simp only [not_le]
  have hm : MeasurableSet {x | g x < 0} := measurableSet_lt hg measurable_const
  rw [dx, Measure.restrict_apply hm]
  by_contra hn
  obtain ⟨K, hs, hK, hpos⟩ := (hm.inter measurableSet_Ioo).exists_lt_isCompact
    (pos_of_ne_zero hn)
  have hsub : K ⊆ Ioo 0 L := hs.trans inter_subset_right
  have hneg : 0 ≤ᵐ[(dx L).restrict K] (fun x => -g x) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact neg_nonneg.mpr (le_of_lt (hs hx).1)
  have hgt : 0 < ∫ x in K, -g x ∂dx L := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae hneg (hf.congr he).neg.integrableOn).mpr
    have hKpos : 0 < dx L K := by
      rw [dx, Measure.restrict_apply hK.measurableSet, inter_eq_self_of_subset_left hsub]
      exact hpos
    exact hKpos.trans_le (measure_mono fun x hx =>
      ⟨neg_ne_zero.mpr (ne_of_lt (hs hx).1), hx⟩)
  rw [integral_neg, ← integral_congr_ae (ae_restrict_of_ae he)] at hgt
  exact (not_lt_of_ge (compact_test hf h hK hsub)) (neg_pos.mp hgt)

end Glass
