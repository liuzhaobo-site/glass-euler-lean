import Paper.Sections.ColumnMeasure
import Paper.Sections.MeshSchedule
import Paper.Sections.ProjectionIntegral

/-! §9.3. The actual rate discrepancy is jointly measurable. On the
physical strip it has integral norm at most the clipping loss, with
the same columns, stationary labels and switches throughout. -/
noncomputable section
open MeasureTheory Set
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {γ H : ℝ} {H₀ : ℝ → ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    {F : MeshRun (Fin L) κ ν N n H}

theorem MeasurableRows.rate_measurable {ι : Type} [Fintype ι]
    {P : ℝ → ℝ → CrossingBook ι κ ν} (hr : MeasurableRows P) (e : Labels ι κ ν) :
    Measurable (fun z : ℝ × ℝ => (P z.1 z.2).rate e) := by
  rcases e with (l|i)|r
  · change Measurable (fun z : ℝ × ℝ => (P z.1 z.2).rate (la l))
    simp_rw [CrossingBook.rate_a]
    exact ((Finset.measurable_fun_sum _ fun i _ => hr.ad l i).add
      (Finset.measurable_fun_sum _ fun r _ => hr.ak l r)).sub
        (Finset.measurable_fun_sum _ fun r _ => Finset.measurable_fun_sum _ fun i _ =>
          Measurable.ite (hr.payer r l) (hr.kd r i).neg measurable_const)
  · change Measurable (fun z : ℝ × ℝ => (P z.1 z.2).rate (ld i))
    simp_rw [CrossingBook.rate_d]
    apply ((Finset.measurable_fun_sum _ fun l _ => ((hr.flag l i).mul (hr.ad l i)).neg).add
      (Finset.measurable_fun_sum _ fun r _ => hr.kd r i)).add
    apply (hr.w i).mul
    exact (Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun j _ =>
      (measurable_const.add (hr.flag l j)).mul (hr.ad l j)).add
        (Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun r _ => hr.ak l r)
  · change Measurable (fun z : ℝ × ℝ => (P z.1 z.2).rate (lk r))
    simp_rw [CrossingBook.rate_stationary]
    exact ((Finset.measurable_fun_sum _ fun l _ => hr.yak l r).add
      (Finset.measurable_fun_sum _ fun i _ => hr.ykd r i)).add
        (Measurable.ite (hr.cell r) (Finset.measurable_fun_sum _ fun l _ =>
          Finset.measurable_fun_sum _ fun i _ => hr.yad l i) measurable_const)

namespace TrialRun.Observables

omit [Fintype κ] [Fintype ν] in
theorem cellCorrection_measurable (ho : F.Observables γ) (hg : 1 < γ)
    (hc : IsCutProfile H₀) (u : Fin (10*N)) (l : Fin L) :
    Measurable (Function.uncurry (cellCorrection γ F.a F.U H₀ N u l)) := by
  have hd := group_correction_measurable F.a F.U γ H₀ (meshWidth 0 N) l hg hc ho.matrix ho.ma ho.xa
  have hm := (F.a.labelDensity_measurable l (ho.xa l) (ho.ma l)).smul (hd.comp measurable_fst)
  have he := hm.indicator (measurable_snd (show MeasurableSet (meshCell 0 N u.val) from
    measurableSet_Icc))
  convert he using 1
  funext z
  by_cases h : z.2 ∈ meshCell 0 N u.val <;> simp [Function.uncurry,cellCorrection,indicator,h]

omit [Fintype κ] [Fintype ν] in
theorem runMixB_measurable (ho : F.Observables γ) (l i : Labels (Fin L) κ ν) :
    Measurable (fun z : ℝ × ℝ => runMixB γ F z.1 z.2 l i) := by
  have hq := bandsQ_measurable F.a F.d F.k ho.xa ho.ma ho.xd ho.md ho.xk ho.massK
  have he : Continuous (fun Z : GasMatrix => Z 0 0) := continuous_id.matrix_elem 0 0
  have hm := he.measurable.comp ho.matrix
  have cv (j) : Measurable (fun z : ℝ × ℝ => F.v z.1 j) := (ho.vel j).comp measurable_fst
  have cr (j) : Measurable (fun z : ℝ × ℝ => F.R z.1 j) := (ho.field j).comp measurable_fst
  have hs := ((hm.mul ((cv l).sub (cv i))).mul (hq l)).mul (hq i)
  exact hs.smul (((cr l).mul (cr i)).sub ((cr i).mul (cr l)))

theorem runMixSum_measurable (ho : F.Observables γ) :
    Measurable (Function.uncurry (runMixSum γ F)) := by
  unfold Function.uncurry runMixSum
  apply Measurable.add
  · apply Measurable.add
    · exact Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun i _ =>
        ho.runMixB_measurable (la l) (ld i)
    · exact Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun k _ =>
        ho.runMixB_measurable (la l) (lk k)
  · exact Finset.measurable_fun_sum _ fun k _ => Finset.measurable_fun_sum _ fun i _ =>
      ho.runMixB_measurable (lk k) (ld i)

theorem rateError_measurable (ho : F.Observables γ) (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hm : MeasurableRows F.P) (S : Finset κ) :
    Measurable (Function.uncurry (rateError γ F H₀ S)) := by
  have hcol := ho.meshColumns_measurable hg hc S
  unfold Function.uncurry rateError
  apply Measurable.sub
  · exact Finset.measurable_fun_sum _ fun e _ =>
      (hm.rate_measurable e).smul ((hcol e).comp measurable_fst)
  · exact ho.runMixSum_measurable.sub (Finset.measurable_fun_sum _ fun u _ =>
      Finset.measurable_fun_sum _ fun l _ => ho.cellCorrection_measurable hg hc u l)

end TrialRun.Observables

theorem MeshRows.rate_integral {r : Fin (10*N) ≃ ν} {tag : CellTag (Fin L) N n}
    {i : Fin (n+1) → Fin (10*N) → κ} {S : Finset κ}
    (hr : MeshRows γ F H₀ r tag i S) (hN : 0 < N) (hg : 1 < γ) (hc : IsCutProfile H₀)
    (ho : F.Observables γ) (hm : MeasurableRows F.P) (hi : ProjectionIntegral γ F H₀ r) :
    IntegrableOn (Function.uncurry (rateError γ F H₀ S)) (strip 1 H) ∧
    (∫ z in strip 1 H, ‖rateError γ F H₀ S z.1 z.2‖) ≤ meshLoss γ F H₀ r := by
  refine hi.residual_iterated (ho.rateError_measurable hg hc hm S).aestronglyMeasurable ?_
  exact ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (hr.rate_error hN)

end Glass
