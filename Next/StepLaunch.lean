import Next.StepRate

/-! §§8.1,8.4. Read prelaunch positions from the a.e. state equation
including the launch endpoint. No pointwise derivative there is needed. -/
noncomputable section
open Set MeasureTheory Filter
namespace Glass
variable {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H τ t y : ℝ} {N : ℕ} {p : P} {u : ℝ → E}
  {f : LaunchBatch H N → P → E → ℝ → E → E}

theorem PrefixSteps.prelaunch (h : PrefixSteps f p u t) (hw : 0 < meshWidth 0 N)
    (ht : t ∈ Icc 0 H) (hu : AbsolutelyContinuousOnInterval u 0 t)
    (B : E →L[ℝ] ℝ) (hz : B (u 0) = y + τ)
    (hv : ∀ j s, s ∈ Ico (launchTime j) (launchEnd j) → s < t → s < τ →
      B (f j p (u (launchTime j)) s (u s)) = -1) :
    ∀ s ∈ Icc 0 (min t τ), B (u s) = y + τ - s := by
  intro s hs
  obtain ⟨htt,hτ⟩ := le_min_iff.mp hs.2
  rw [(h.project hw ht hu B).2 s ⟨hs.1,htt⟩,hz]
  have he : ∀ᵐ r ∂volume.restrict (Icc 0 s), B (actualRate hw f p u r) = -1 := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr' : r ∈ Ico 0 H := ⟨hr.1.le,hr.2.trans_le (htt.trans ht.2)⟩
    obtain ⟨j,hj⟩ := launchTime_step hw hr'
    have hh : r ∈ Ico (launchTime j) (launchEnd j) := by
      rw [(launchEnd_spec hw j).1]
      exact ⟨hj.1,lt_min hr'.2 hj.2⟩
    rw [actualRate_eq hw hh]
    exact hv j r hh (hr.2.trans_le htt) (hr.2.trans_le hτ)
  have eq : (∫ r in Icc 0 s, B (actualRate hw f p u r)) = ∫ _ in Icc (0:ℝ) s, (-1:ℝ) :=
    integral_congr_ae he
  rw [eq,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hs.1,
    intervalIntegral.integral_const,smul_eq_mul]
  ring

end Glass
