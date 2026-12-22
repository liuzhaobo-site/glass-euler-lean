import Paper.Sections.BookIntegrable
import Paper.Sections.TotalStrength
import Paper.Sections.EdgeThreshold

/-! Only require the column and bracket tests until the first exit.
The bound on total running masses on the full interval is a conclusion. -/
noncomputable section
open MeasureTheory Filter Set
namespace Glass
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H V h B : ℝ}
    (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)
    (P : ℝ → ℝ → CrossingBook ι κ ν)


structure TrialData : Prop where
  ba : a.Balances (spaceRate P ∘ la)
  bd : d.Balances (spaceRate P ∘ ld)
  bk : k.Balances (spaceRate P ∘ lk)
  rate : ∀ n, AEStronglyMeasurable (fun z : ℝ × ℝ => (P z.1 z.2).rate n)
    ((volume.restrict (Icc 0 H)).prod volume)
  gain : ∀ l, AEStronglyMeasurable (fun z : ℝ × ℝ => (P z.1 z.2).gain l)
    ((volume.restrict (Icc 0 H)).prod volume)
  input : ∀ i, AEStronglyMeasurable (fun z : ℝ × ℝ => (P z.1 z.2).input i)
    ((volume.restrict (Icc 0 H)).prod volume)

variable {a d k P}

omit [Fintype ι] in
theorem TrialBand.before_balances {j : SpeedBand} {F : TrialBand ι j H}
    {r : ι → ℝ → ℝ} (hr : F.Balances r) {t : ℝ} (ht : t ∈ Icc 0 H) :
    (F.before ht).Balances r :=
  ⟨fun l => (hr.1 l).mono_set (Icc_subset_Icc_right ht.2),
   fun l s hs => hr.2 l s (Icc_subset_Icc_right ht.2 hs)⟩

theorem TrialData.before (hd : TrialData a d k P) {t : ℝ} (ht : t ∈ Icc 0 H) :
    TrialData (a.before ht) (d.before ht) (k.before ht) P := by
  have hm : ((volume.restrict (Icc 0 t)).prod (volume : Measure ℝ)) ≤
      (volume.restrict (Icc 0 H)).prod volume :=
    Measure.prod_mono (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl) le_rfl
  exact ⟨TrialBand.before_balances hd.ba ht, TrialBand.before_balances hd.bd ht,
    TrialBand.before_balances hd.bk ht, fun n => (hd.rate n).mono_measure hm,
    fun l => (hd.gain l).mono_measure hm, fun i => (hd.input i).mono_measure hm⟩

theorem TrialData.trial (hd : TrialData a d k P) (hh : 0 < h) (hB : 0 ≤ B)
    (hr : BookRows a d k P h B) : BookTrial a d k P h B :=
  hr.trial hh hB hd.ba hd.bd hd.bk hd.rate hd.gain hd.input

theorem TrialData.bootstrap (hd : TrialData a d k P)
    (hH : 0 ≤ H) (hV : 0 < V) (hh : 0 < h) (hB : 0 ≤ B)
    (hs : 24*spendCoeff h B*V < 1) (h₀ : a.total 0 + d.total 0 + k.total 0 ≤ V)
    (hr : ∀ t, ∀ ht : t ∈ Icc 0 H, a.total t + d.total t + k.total t ≤ 2*V →
      BookRows (a.before ht) (d.before ht) (k.before ht) P h B) :
    BookTrial a d k P h B ∧ TotalStrength a d k P (24*spendCoeff h B) (8*(2*B/h)) V := by
  have he := mass_bootstrap hV (by unfold spendCoeff; positivity : 0 ≤ 24*spendCoeff h B)
    hs ((a.continuous_total.add d.continuous_total).add k.continuous_total) h₀
    (fun t ht hb => ((hd.before ht).trial hh hB (hr t ht hb)).total hV hh hB hs h₀ t
      (right_mem_Icc.mpr ht.1)) H (right_mem_Icc.mpr hH)
  have hmax : a.total H + d.total H + k.total H ≤ 2*V := by
    change a.total H + d.total H + k.total H ≤ V + 24*spendCoeff h B*V^2 at he
    linarith only [he,mul_lt_mul_of_pos_right hs hV]
  have hu := hd.trial hh hB (hr H (right_mem_Icc.mpr hH) hmax)
  exact ⟨hu,hu.strength hH hV hh hB hs h₀⟩

end Glass
