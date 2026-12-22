import Paper.Sections.SpatialTest
import Mathlib.Analysis.SpecificLimits.Basic

/-! Interior support margins and removal of spatial cutoffs in §3. -/

open Set MeasureTheory Filter Function
open scoped Topology ContDiff
namespace Glass

/-- A single support margin works for all smaller averaging lengths. -/
theorem cutoff_margin {L : ℝ} (hL : 0 < L) {ψ : ℝ → ℝ}
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ioo 0 L) :
    ∃ d : ℝ, 0 < d ∧ d < L ∧ ∀ h : ℝ, 0 < h → h ≤ d → tsupport ψ ⊆ Ioo 0 (L-h) := by
  obtain ⟨b, hb, hmax⟩ := (IsCompact.insert hc 0).exists_isGreatest (insert_nonempty _ _)
  have hb₀ : 0 ≤ b := hmax (mem_insert _ _)
  have hbL : b < L := by
    rcases hb with rfl | hb
    · exact hL
    · exact (hs hb).2
  refine ⟨(L-b)/2, by linarith, by linarith, fun h _ hd x hx => ⟨(hs hx).1, ?_⟩⟩
  have hxb : x ≤ b := hmax (mem_insert_of_mem _ hx)
  linarith

/-- The interval is exhausted by compact sets with smooth cutoffs equal to
one on them. No sign assumption is needed on the integrand. -/
theorem remove_cutoff {L B : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hf : Integrable f (dx L))
    (hb : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 L →
      (∀ x, ψ x ∈ Icc (0 : ℝ) 1) → (∫ x, ψ x * f x ∂dx L) ≤ B) :
    (∫ x, f x ∂dx L) ≤ B := by
  let δ (n : ℕ) := L * (1 / ((n : ℝ) + 1))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul L
  have hex (n : ℕ) : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Ioo 0 L ∧ (∀ x, ψ x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x ∈ Icc (δ n) (L - δ n), ψ x = 1 := by
    have hpos : 0 < δ n := by unfold δ; positivity
    have hsub : Icc (δ n) (L - δ n) ⊆ Ioo 0 L := Icc_subset_Ioo hpos (sub_lt_self L hpos)
    obtain ⟨V, ho, hv, hvs⟩ := normal_exists_closure_subset isClosed_Icc isOpen_Ioo hsub
    obtain ⟨ψ, hd, hr, he, h₁⟩ :=
      exists_contDiff_support_eq_eq_one_iff (n := ⊤) ho isClosed_Icc hv
    have hs : tsupport ψ ⊆ Ioo 0 L := by rwa [tsupport, he]
    exact ⟨ψ, hd, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      (hs.trans Ioo_subset_Icc_self), hs, fun x => hr (mem_range_self _),
      fun x hx => (h₁ x).mp hx⟩
  choose ψ hd hc hs hr he using hex
  have hlim : Tendsto (fun n => ∫ x, ψ n x * f x ∂dx L) atTop (𝓝 (∫ x, f x ∂dx L)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) ?_ hf.norm ?_ ?_
    · exact fun n => (hd n).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable
    · intro n
      filter_upwards with x
      rw [norm_mul, Real.norm_of_nonneg (hr n x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hr n x).2
    · unfold dx
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hδ.eventually (gt_mem_nhds hx.1),
        hδ.eventually (gt_mem_nhds (sub_pos.mpr hx.2))] with n hn hn'
      rw [he n x ⟨hn.le, by linarith [hn'.le]⟩, one_mul]
  exact le_of_tendsto hlim (Eventually.of_forall fun n => hb (ψ n) (hd n) (hc n) (hs n) (hr n))

end Glass
