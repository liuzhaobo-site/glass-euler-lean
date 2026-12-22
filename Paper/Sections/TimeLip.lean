import Paper.Sections.SlopeBound
import Paper.Sections.MeanLip

open MeasureTheory Set Filter
open scoped Topology
namespace Glass

/-- The constant depends only on the centre and γ. Both times may be endpoints. -/
theorem time_lip {γ : ℝ} (hg : 1 < γ) {p : State} (hp : Physical γ p) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ L T ρ : ℝ, 0 < L → 0 < T → 0 < ρ → ρ ≤ r →
      ∀ U, Admissible γ L T U → Budget L T p ρ U →
        ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, l1 L (U t) (U s) ≤ C * ρ * |t-s| := by
  obtain ⟨r,C,hr,hC,est⟩ := slope_bound hg hp
  refine ⟨r,C,hr,hC,?_⟩
  intro L T ρ hL hT hρ hρr U hu hb
  have h (s : ℝ) (hs : s ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
      l1 L (U t) (U s) ≤ C * ρ * (t-s) := by
    have hl := l1_exhaust hL (hb.2 t ht).1 (hb.2 s hs).1
    have hr' : Tendsto (fun h : ℝ => C * ρ * (t-s) + h * ρ) (𝓝[>] 0)
        (𝓝 (C * ρ * (t-s))) := by
      have hcont : Continuous (fun h : ℝ => C * ρ * (t-s) + h * ρ) := by fun_prop
      simpa [ContinuousWithinAt] using hcont.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)
    apply le_of_tendsto_of_tendsto hl hr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hL)]
      with h hh hh'
    exact profile_lip_interior hg hT hh hh' hu hb.1 hs ht hst
      (fun u ht' => est L ρ h hρ hρr hh hh' U u (hb.2 u ht')) hρ
      ((le_add_left le_rfl).trans (hb.2 t ht).2) ((le_add_left le_rfl).trans (hb.2 s hs).2)
  intro s hs t ht
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact h s hs t ht hst
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
    simpa only [l1, norm_sub_rev (U s _) (U t _)] using h t ht s hs hts

end Glass

