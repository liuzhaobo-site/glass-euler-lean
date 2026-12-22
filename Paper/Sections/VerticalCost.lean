import Paper.Sections.BookCompensator
import Paper.Sections.ProjectionCost

/-! §9.2. Evaluate (8.3) on every fixed vertical, including cell endpoints.
The mass budget can be obtained from the signed accounts without first
assuming that the compensators are at a fixed point. -/
open Set MeasureTheory
namespace Glass
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H V h B : ℝ}

theorem TrialBand.vertical_cost (a : TrialBand ι .a H) (hH : 0 ≤ H) (ha : a.total H ≤ 2*V)
    (x : ℝ) : IntegrableOn (fun t => bandDensity a.X a.m a.φ t x) (Ioo 0 H) ∧
      (∫ t in Ioo 0 H, bandDensity a.X a.m a.φ t x) ≤ 4*V := by
  have hi := a.translated_integrable (Y := fun _ => x) continuousOn_const 0
  simp only [add_zero] at hi
  refine ⟨hi.mono_set Ioo_subset_Icc_self,?_⟩
  rw [restrict_Ioo_eq_restrict_Icc]
  exact a.transverse_of_total hH ha (i := .k) (fun h => by cases h)
    (LipschitzWith.const x).lipschitzOnWith (stationary_speed H x)

variable {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}

/-- The total positive inflow of an a label is its integrated gain.
Charges decrease the signed balance and can be dropped in an upper bound. -/
theorem BookTrial.total_earned (ht : BookTrial a d k P h B) (hH : 0 ≤ H) :
    a.total H ≤ (∑ l, a.m l 0) + ∑ l, runningGain P l H := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  obtain ⟨s,hs,he,_⟩ := runningMass_attains (a.cont l) (right_mem_Icc.mpr hH)
  have hm := ht.debitBalance hH l
  have hdebit : 0 ≤ runningDebit P H l s := by
    rw [runningDebit,intervalIntegral.integral_of_le hs.1,← integral_Icc_eq_integral_Ioc]
    exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset
      (Icc_subset_Icc_right hs.2) (hm.positive.mono fun _ h => h.2))
  have hgain := ht.runningGain_mono l hs (right_mem_Icc.mpr hH) hs.2
  have hpos := ht.runningGain_mono l (left_mem_Icc.mpr hH) (right_mem_Icc.mpr hH) hH
  rw [he,hm.mass s hs,ht.signed_account l hs]
  exact max_le ((sub_le_self _ hdebit).trans (add_le_add_right hgain _))
    (add_nonneg (a.pos l 0 (left_mem_Icc.mpr hH)) (by simpa [runningGain] using hpos))

theorem BookTrial.vertical_cost (ht : BookTrial a d k P h B) (hH : 0 ≤ H)
    (x : ℝ) : IntegrableOn (fun t => bandDensity a.X a.m a.φ t x) (Ioo 0 H) ∧
      (∫ t in Ioo 0 H, bandDensity a.X a.m a.φ t x) ≤
        2*((∑ l, a.m l 0) + ∑ l, runningGain P l H) := by
  let W := (∑ l, a.m l 0) + ∑ l, runningGain P l H
  have hu : a.total H ≤ 2*(W/2) := (ht.total_earned hH).trans_eq (by change W = _; ring)
  obtain ⟨hi,hb⟩ := a.vertical_cost hH hu x
  exact ⟨hi,hb.trans_eq (by change _ = 2*W; ring)⟩

theorem TotalStrength.vertical_cost {C K : ℝ} (hs : TotalStrength a d k P C K V)
    (hH : 0 ≤ H) (he : Real.exp (K*V) ≤ 2) (x : ℝ) :
    IntegrableOn (fun t => bandDensity a.X a.m a.φ t x) (Ioo 0 H) ∧
      (∫ t in Ioo 0 H, bandDensity a.X a.m a.φ t x) ≤ 4 * ∑ l, a.m l 0 :=
  a.vertical_cost hH (hs.initialA hH he) x

end Glass
