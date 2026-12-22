import Paper.Sections.GapTranslate

/-! §9.3. Cost of all translates within two fourth powers of the
mesh width of the a-centres. Overlapping tubes are counted separately. -/
noncomputable section
open MeasureTheory Set
namespace Glass

variable {L : ℕ} {κ : Type} [Fintype κ] {j : SpeedBand} {H V ω : ℝ}
    (a : TrialBand (Fin L) .a H) (G : TrialBand κ j H)

def sweptCost (ω t : ℝ) :=
  ∑ l, ∫ y in Icc (a.X l t - 2*ω^4) (a.X l t + 2*ω^4),
    bandDensity G.X G.m G.φ t y

theorem sweptCost_nonneg (ω : ℝ) {t : ℝ} (ht : t ∈ Icc 0 H) :
    0 ≤ sweptCost a G ω t :=
  Finset.sum_nonneg fun _ _ => integral_nonneg (G.density_nonneg t ht)

theorem swept_single (hne : SpeedBand.a ≠ j) (hH : 0 ≤ H) (hg : G.total H ≤ 2*V)
    (l : Fin L) (ω : ℝ) :
    let U := fun t => ∫ y in Icc (a.X l t - 2*ω^4) (a.X l t + 2*ω^4),
      bandDensity G.X G.m G.φ t y
    IntegrableOn U (Ioo 0 H) ∧ (∫ t in Ioo 0 H, U t) ≤ 16*ω^4*V := by
  intro U
  let Y := fun t => a.X l t - 2*ω^4
  have hy : ContinuousOn Y (Icc 0 H) := (a.lip l).continuousOn.sub continuousOn_const
  have hw : 0 ≤ 4*ω^4 := by positivity
  have htr (z : ℝ) (_ : z ∈ Icc 0 (4*ω^4)) :
      (∫ t in Icc 0 H, bandDensity G.X G.m G.φ t (Y t+z)) ≤ 4*V := by
    simp only [Y,show ∀ t, a.X l t - 2*ω^4 + z = a.X l t + (z-2*ω^4) by intro t; ring]
    exact G.translate_bound hne hH (a.lip l) (a.speed l) hg _
  obtain ⟨hi,hu⟩ := gap_rectangle le_rfl hH le_rfl hw hy G.density_continuous
    G.density_nonneg htr
  have he (t : ℝ) :
      (∫ z in Icc 0 (4*ω^4), bandDensity G.X G.m G.φ t (Y t+z)) = U t := by
    have ht : Y t ≤ a.X l t + 2*ω^4 := by unfold Y; linarith
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hw,
      intervalIntegral.integral_comp_add_left,add_zero,
      show Y t + 4*ω^4 = a.X l t + 2*ω^4 by unfold Y; ring,
      intervalIntegral.integral_of_le ht,← integral_Icc_eq_integral_Ioc]
  simp_rw [he] at hi hu
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hH).mp hi,?_⟩
  rw [intervalIntegral.integral_of_le hH,integral_Ioc_eq_integral_Ioo] at hu
  exact hu.trans_eq (by ring)

theorem swept_tube_count (hne : SpeedBand.a ≠ j) (hH : 0 ≤ H) (hg : G.total H ≤ 2*V)
    (ω : ℝ) :
    IntegrableOn (sweptCost a G ω) (Ioo 0 H) ∧
    (∫ t in Ioo 0 H, sweptCost a G ω t) ≤ 16*L*ω^4*V := by
  have h := swept_single a G hne hH hg
  unfold sweptCost
  refine ⟨integrable_finsetSum _ (fun l _ => (h l ω).1),?_⟩
  rw [integral_finsetSum _ (fun l _ => (h l ω).1)]
  refine (Finset.sum_le_sum fun l _ => (h l ω).2).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem swept_tube (hne : SpeedBand.a ≠ j) (hH : 0 ≤ H) (hw : ω ∈ Ioc (0:ℝ) (1/16))
    (hL : L*ω^3 ≤ 1/16) (hg : G.total H ≤ 2*V) :
    IntegrableOn (sweptCost a G ω) (Ioo 0 H) ∧
    (∫ t in Ioo 0 H, sweptCost a G ω t) ≤ ω*V := by
  have hv : 0 ≤ V := by linarith only [hg,G.nonneg_total (right_mem_Icc.mpr hH)]
  obtain ⟨hi,hb⟩ := swept_tube_count a G hne hH hg ω
  refine ⟨hi,hb.trans (mul_le_mul_of_nonneg_right ?_ hv)⟩
  linarith only [mul_le_mul_of_nonneg_right hL hw.1.le]

end Glass
