import BoundaryTargets12
import Paper.Sections.WeakClosed

/-! Interchanging the essential spatial trace and the time integral.
No variation or continuity of the time boundary values is assumed. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace Glass.Boundary12

theorem strong_section {a M : ℝ} {F : ℝ × ℝ → ℝ}
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : Measurable F) (hM : 0 ≤ M)
    (hb : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, F (t,x) ≤ M)
    (ht : ∀ᵐ t ∂μ, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
      ∀ᵐ x ∂ν, |x-a| < r → F (t,x) ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᵐ x ∂ν,
      |x-a| < r → (∫ t, F (t,x) ∂μ) ≤ ε := by
  classical
  intro ε hε
  have hμ : 0 ≤ μ.real univ := measureReal_nonneg
  let e := ε / (μ.real univ + 1)
  have he : 0 < e := by unfold e; positivity
  let d (n : ℕ) : ℝ := 1/(n+1:ℝ)
  let S (n : ℕ) := {z : ℝ × ℝ | |z.2-a| < d n ∧ e < F z}
  have hS (n : ℕ) : MeasurableSet (S n) := (measurableSet_lt
    (continuous_abs.measurable.comp (measurable_snd.sub measurable_const)) measurable_const).inter
      (measurableSet_lt measurable_const hm)
  let b (n : ℕ) (t : ℝ) := ν (Prod.mk t ⁻¹' S n)
  let R (n : ℕ) (t : ℝ) := if b n t = 0 then e else M+e
  have hmR (n) : Measurable (R n) :=
    Measurable.ite ((measurable_measure_prodMk_left (ν := ν) (hS n))
      (measurableSet_singleton 0)) measurable_const measurable_const
  have hbR (n t) : ‖R n t‖ ≤ M+e := by
    rw [Real.norm_eq_abs]
    unfold R
    split
    · rw [abs_of_pos he]; linarith
    rw [abs_of_pos (by positivity)]
  have hi (n) : Integrable (R n) μ :=
    (integrable_const _).mono' (hmR n).aestronglyMeasurable (Eventually.of_forall (hbR n))
  have hlim : Tendsto (fun n => ∫ t, R n t ∂μ) atTop (𝓝 (∫ _t, e ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M+e)
      (fun n => (hmR n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall (hbR n)) ?_
    filter_upwards [ht] with t h
    obtain ⟨r,hr,hx⟩ := h e he
    have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hd.eventually (gt_mem_nhds hr)] with n hn
    have hz : b n t = 0 := by
      unfold b
      have he' : ∀ᵐ x ∂ν, ¬ (|x-a| < d n ∧ e < F (t,x)) := by
        filter_upwards [hx] with x h'
        exact fun hbad => (h' (hbad.1.trans hn)).not_gt hbad.2
      simpa only [S,preimage_ofPred_eq,not_not] using ae_iff.mp he'
    exact (ite_eq_left hz).symm
  have hz : (∫ _t, e ∂μ) < ε := by
    rw [integral_const,smul_eq_mul]
    have heq : (μ.real univ + 1)*e = ε := mul_div_cancel₀ _ (by positivity)
    linarith only [he,heq]
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds hz)).exists
  have hxy : ∀ᵐ x ∂ν, ∀ᵐ t ∂μ, |x-a| < d n → F (t,x) ≤ R n t := by
    apply (Measure.ae_ae_comm (μ := μ) (ν := ν)
      (p := fun t x => |x-a| < d n → F (t,x) ≤ R n t) ?_).mp
    · filter_upwards [hb] with t ht
      by_cases h : b n t = 0
      · have hx : ∀ᵐ x ∂ν, (t,x) ∉ S n := by
          rw [ae_iff]
          simpa only [S,preimage_ofPred_eq,mem_ofPred_eq,not_not] using (show ν (Prod.mk t ⁻¹' S n) = 0 from h)
        filter_upwards [hx] with x hx h'
        unfold R
        rw [ite_eq_left h]
        exact le_of_not_gt fun he => hx ⟨h',he⟩
      filter_upwards [ht] with x hx _
      unfold R
      rw [ite_eq_right h]
      exact hx.trans (le_add_of_nonneg_right he.le)
    simp only [imp_iff_not_or]
    exact (measurableSet_lt
      (continuous_abs.measurable.comp (measurable_snd.sub measurable_const)) measurable_const).compl.union
        (measurableSet_le hm ((hmR n).comp measurable_fst))
  refine ⟨d n,by unfold d; positivity,?_⟩
  filter_upwards [hxy] with x hx hx'
  by_cases hi' : Integrable (fun t => F (t,x)) μ
  · exact (integral_mono_ae hi' (hi n) (hx.mono fun t ht => ht hx')).trans hn.le
  rw [integral_undef hi']
  exact hε.le

end Glass.Boundary12
