import Paper.Sections.BookTrial

/-! §8.2. In the d family the input is separated from the new mass
distributed at launches. The signed balance precedes the positive part. -/
open Set MeasureTheory Filter
namespace Glass

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H h B : ℝ}
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}

theorem BookTrial.birth_integrable (ht : BookTrial a d k P h B) (i : κ) :
    Integrable (fun z : ℝ × ℝ => (P z.1 z.2).birth i)
      ((volume.restrict (Icc 0 H)).prod volume) := by
  apply ((ht.rate (ld i)).sub (ht.input i)).congr
  exact Eventually.of_forall fun z => by
    simp only [Pi.sub_apply,CrossingBook.rate_d,add_sub_cancel_left]

theorem BookTrial.creditBalance (ht : BookTrial a d k P h B) (hH : 0 ≤ H) (i : κ) :
    InputBalance d a k h B i (d.signedMass (spaceRate P ∘ ld) i) (credit P H i)
      0 (fun t x => (P t x).input i) := by
  obtain ⟨hac,h₀,hm,hd⟩ := d.signed_balance ht.bd hH i
  have hb := ht.birth_integrable i
  have hi := ht.input i
  refine ⟨hac,h₀,hm,?_,?_,hi.integral_prod_left.aestronglyMeasurable,?_,?_⟩
  · apply hb.integral_prod_left.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t hmem
    rw [credit,Set.indicator_of_mem hmem]
  · filter_upwards [ae_restrict_mem measurableSet_Icc,ht.rows] with t hmem hrows
    rw [credit,Set.indicator_of_mem hmem]
    refine ⟨integral_nonneg_of_ae ?_,le_rfl⟩
    filter_upwards [hrows] with x hx
    obtain ⟨_,_,_,_,hr⟩ := hx
    exact hr.birth_nonneg (a.density_pos hmem x) (d.density_pos hmem x)
      (k.density_pos hmem x) i
  · filter_upwards [ae_restrict_mem measurableSet_Icc,ht.rows] with t hmem hrows
    filter_upwards [hrows] with x hx
    obtain ⟨_,_,_,_,hr⟩ := hx
    obtain ⟨ha,hk⟩ := hr.inputShare (a.density_pos hmem x) (d.density_pos hmem x)
      (k.density_pos hmem x) i
    rw [← hm t hmem]
    exact ⟨_,_,ha,hk,rfl⟩
  · filter_upwards [hd,ae_restrict_mem measurableSet_Icc,hi.prod_right_ae,
      hb.prod_right_ae] with t he hmem hi' hb'
    rw [he,Function.comp_apply,spaceRate,credit,Set.indicator_of_mem hmem,
      Pi.zero_apply,sub_zero,← integral_add hi' hb']
    exact integral_congr_ae (Eventually.of_forall fun x => (P t x).rate_d i)

/-- A principal d label carries no launch weights. The indicator makes the
identity global, including times outside the trial interval. -/
theorem credit_zero (P : ℝ → ℝ → CrossingBook ι κ ν) (H : ℝ) (i : κ)
    (hi : ∀ t ∈ Icc 0 H, ∀ᵐ x, (P t x).w i = 0) : credit P H i = 0 := by
  funext t
  by_cases ht : t ∈ Icc 0 H
  · rw [credit,Set.indicator_of_mem ht,Pi.zero_apply]
    exact integral_eq_zero_of_ae ( (hi t ht).mono fun x hx => (P t x).birth_zero i hx)
  rw [credit,Set.indicator_of_notMem ht,Pi.zero_apply]

end Glass
