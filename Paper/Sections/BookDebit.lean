import Paper.Sections.BookTrial

/-! The debit to a compensator is integrated separately. This keeps the
upper growth factor valid even on intervals where the balance goes negative. -/
noncomputable section
open MeasureTheory Filter Set
namespace Glass
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H V h B : ℝ}
    (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)
    (P : ℝ → ℝ → CrossingBook ι κ ν)


variable {a d k P}
theorem BookTrial.debitBalance (ht : BookTrial a d k P h B) (hH : 0 ≤ H) (l : ι) :
    InputBalance a d k h B l (a.signedMass (spaceRate P ∘ la) l) 0 (debit P H l)
      (fun t x => (P t x).gain l) := by
  obtain ⟨hc,h₀,hm,hd⟩ := a.signed_balance ht.ba hH l
  refine ⟨hc,h₀,hm,integrableOn_zero,?_,(ht.gain l).integral_prod_left.aestronglyMeasurable,?_,?_⟩
  · filter_upwards [ht.rows,ae_restrict_mem measurableSet_Icc] with t hr ht'
    refine ⟨le_rfl,?_⟩
    rw [debit,indicator_of_mem ht']
    apply integral_nonneg_of_ae
    filter_upwards [hr] with x hx
    obtain ⟨_,_,_,_,hs⟩ := hx
    exact hs.charge_nonneg (d.density_pos ht' x) (k.density_pos ht' x) l
  · filter_upwards [ht.rows,ae_restrict_mem measurableSet_Icc] with t hr ht'
    filter_upwards [hr] with x hx
    obtain ⟨_,_,_,_,hs⟩ := hx
    obtain ⟨ha,hb⟩ := hs.gainShare (a.density_pos ht' x) (d.density_pos ht' x)
      (k.density_pos ht' x) l
    rw [← hm t ht']
    exact ⟨_,_,ha,hb,rfl⟩
  · filter_upwards [hd,(ht.gain l).prod_right_ae,(ht.rate (la l)).prod_right_ae,
      ae_restrict_mem measurableSet_Icc] with t ht₁ hgi hri ht'
    have he : (fun x => (P t x).charge l) =
        (fun x => (P t x).gain l - (P t x).rate (la l)) := by
      funext x
      rw [CrossingBook.rate_a,sub_sub_cancel]
    rw [ht₁,Function.comp_apply,spaceRate,Pi.zero_apply,add_zero,debit,indicator_of_mem ht',
      he,integral_sub hgi hri,sub_sub_cancel]

omit [Fintype ι] in
theorem debit_zero (P : ℝ → ℝ → CrossingBook ι κ ν) (H : ℝ) (l : ι)
    (hl : ∀ t ∈ Icc 0 H, ∀ᵐ x, ∀ r, (P t x).payer r ≠ l) : debit P H l = 0 := by
  funext t
  rw [debit,Pi.zero_apply]
  by_cases ht : t ∈ Icc 0 H
  · rw [indicator_of_mem ht]
    exact integral_eq_zero_of_ae (by
      filter_upwards [hl t ht] with x hx using (P t x).charge_zero l hx)
  exact indicator_of_notMem ht _

end Glass
