import Paper.Sections.Motion

/-! A sufficient regularity condition stated directly on the three pairs
of scalar solutions, weights, and routing indicators. -/
noncomputable section
open MeasureTheory Filter Set
namespace Glass
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H V h B : ℝ}
    (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)
    (P : ℝ → ℝ → CrossingBook ι κ ν)


open scoped Classical

structure MeasurableRows : Prop where
  w : ∀ i, Measurable (fun z : ℝ × ℝ => (P z.1 z.2).w i)
  flag : ∀ l i, Measurable (fun z : ℝ × ℝ => (P z.1 z.2).D l i)
  cell : ∀ r, MeasurableSet {z : ℝ × ℝ | (P z.1 z.2).dest = r}
  payer : ∀ r l, MeasurableSet {z : ℝ × ℝ | (P z.1 z.2).payer r = l}
  ad : ∀ l i, Measurable (fun z : ℝ × ℝ => (P z.1 z.2).ad l i)
  ak : ∀ l r, Measurable (fun z : ℝ × ℝ => (P z.1 z.2).ak l r)
  kd : ∀ r i, Measurable (fun z : ℝ × ℝ => (P z.1 z.2).kd r i)
  yad : ∀ l i, Measurable (fun z : ℝ × ℝ => (P z.1 z.2).yad l i)
  yak : ∀ l r, Measurable (fun z : ℝ × ℝ => (P z.1 z.2).yak l r)
  ykd : ∀ r i, Measurable (fun z : ℝ × ℝ => (P z.1 z.2).ykd r i)

variable {P}
theorem MeasurableRows.data (hr : MeasurableRows P)
    (ha : a.Balances (spaceRate P ∘ la)) (hd : d.Balances (spaceRate P ∘ ld))
    (hk : k.Balances (spaceRate P ∘ lk)) :
    TrialData a d k P ∧ StationaryMeasurable P H := by
  have gain (l) : Measurable (fun z : ℝ × ℝ => (P z.1 z.2).gain l) :=
    (Finset.measurable_fun_sum _ fun i _ => hr.ad l i).add
      (Finset.measurable_fun_sum _ fun r _ => hr.ak l r)
  have input (i) : Measurable (fun z : ℝ × ℝ => (P z.1 z.2).input i) :=
    (Finset.measurable_fun_sum _ fun l _ => ((hr.flag l i).mul (hr.ad l i)).neg).add
      (Finset.measurable_fun_sum _ fun r _ => hr.kd r i)
  have drift (r) : Measurable (fun z : ℝ × ℝ => (P z.1 z.2).driftK r) :=
    (Finset.measurable_fun_sum _ fun l _ => hr.yak l r).add
      (Finset.measurable_fun_sum _ fun i _ => hr.ykd r i)
  refine ⟨⟨ha,hd,hk,?_,fun l => (gain l).aestronglyMeasurable,
    fun i => (input i).aestronglyMeasurable⟩, fun r => (drift r).aestronglyMeasurable⟩
  intro n
  apply Measurable.aestronglyMeasurable
  rcases n with (l|i)|r
  · change Measurable (fun z : ℝ × ℝ => (P z.1 z.2).rate (la l))
    simp_rw [CrossingBook.rate_a]
    apply (gain l).sub
    exact Finset.measurable_fun_sum _ fun r _ => Finset.measurable_fun_sum _ fun i _ =>
      Measurable.ite (hr.payer r l) (hr.kd r i).neg measurable_const
  · change Measurable (fun z : ℝ × ℝ => (P z.1 z.2).rate (ld i))
    simp_rw [CrossingBook.rate_d]
    apply (input i).add
    apply (hr.w i).mul
    exact (Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun j _ =>
      (measurable_const.add (hr.flag l j)).mul (hr.ad l j)).add
        (Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun r _ => hr.ak l r)
  · change Measurable (fun z : ℝ × ℝ => (P z.1 z.2).rate (lk r))
    simp_rw [CrossingBook.rate_stationary]
    exact (drift r).add (Measurable.ite (hr.cell r) (Finset.measurable_fun_sum _ fun l _ =>
      Finset.measurable_fun_sum _ fun i _ => hr.yad l i) measurable_const)

end Glass
