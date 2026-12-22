import Next.CubicLimit

open Filter Set MeasureTheory Metric
open scoped Topology ENNReal
namespace Glass

/-- Lower semicontinuity with a common representative for both terms.
This applies in particular to the Euclidean acoustic plane. Passing the
two budgets to a joint limit keeps the coefficient in their sum. -/
theorem acoustic_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ℕ → ℝ → E} {u : ℝ → E} {M : ℝ}
    (hb : ∀ n, (⨆ x ∈ Ioo (0:ℝ) 1, ENNReal.ofReal ‖f n x‖) +
      eVariationOn (f n) (Ioo 0 1) ≤ ENNReal.ofReal M)
    (hi : ∀ n, Integrable (f n) (dx 1)) (hu : Integrable u (dx 1))
    (ht : Tendsto (fun n => ∫ x, ‖f n x - u x‖ ∂dx 1) atTop (𝓝 0)) :
    ∃ g : ℝ → E, u =ᵐ[dx 1] g ∧ (⨆ x ∈ Ioo (0:ℝ) 1, ENNReal.ofReal ‖g x‖) +
      eVariationOn g (Ioo 0 1) ≤ ENNReal.ofReal M := by
  have hm : TendstoInMeasure (dx 1) f atTop u := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)
    have h := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    exact (ofReal_integral_norm_eq_lintegral_enorm ((hi n).sub hu)).trans
      (eLpNorm_one_eq_lintegral_enorm ((hi n).sub hu).aestronglyMeasurable).symm
  obtain ⟨σ,_,hσ⟩ := hm.exists_seq_tendsto_ae
  let F := fun n => f (σ n)
  let I := Ioo (0:ℝ) 1
  let b := fun n => ((⨆ x ∈ I, ENNReal.ofReal ‖F n x‖),eVariationOn (F n) I)
  have hb' (n) : (b n).1 + (b n).2 ≤ ENNReal.ofReal M := hb (σ n)
  obtain ⟨c,_,hc⟩ := along_limit isCompact_univ b (fun _ => mem_univ _)
  have hsum : c.1 + c.2 ≤ ENNReal.ofReal M :=
    le_of_tendsto (hc.fst_nhds.add hc.snd_nhds) (Eventually.of_forall hb')
  have hle (x) (hx : x ∈ I) (n) : ENNReal.ofReal ‖F n x‖ ≤ (b n).1 :=
    le_iSup₂_of_le x hx le_rfl
  have hmem (x) (hx : x ∈ I) (n) :
      F n x ∈ closedBall (0:E) (ENNReal.ofReal M).toReal := by
    rw [mem_closedBall,dist_zero_right]
    have h := (hle x hx n).trans ((le_add_right le_rfl).trans (hb' n))
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  choose! g _ hg using fun x hx =>
    along_limit (isCompact_closedBall (0:E) (ENNReal.ofReal M).toReal)
      (fun n => F n x) (hmem x hx)
  refine ⟨g,?_,le_trans (add_le_add ?_ ?_) hsum⟩
  · unfold dx at hσ ⊢
    filter_upwards [hσ,ae_restrict_mem measurableSet_Ioo] with x ht' hx
    exact tendsto_nhds_unique (ht'.mono_left along_le) (hg x hx)
  · refine iSup_le fun x => iSup_le fun hx => ?_
    exact le_of_tendsto_of_tendsto (ENNReal.tendsto_ofReal (hg x hx).norm) hc.fst_nhds
      (Eventually.of_forall (hle x hx))
  · by_contra! h
    obtain ⟨a,ha,ha'⟩ := exists_between h
    obtain ⟨n,hn,hn'⟩ := ((eVariationOn.lowerSemicontinuous_aux (F := F) hg ha').and
      (hc.snd_nhds.eventually (gt_mem_nhds ha))).exists
    exact hn.not_ge (le_of_lt hn')

end Glass
