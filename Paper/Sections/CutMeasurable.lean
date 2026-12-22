import Paper.Sections.CutIntegral
import Paper.Sections.Compatibility
import Paper.Sections.Trial

/-! The time-integrated cut estimates for actual blend coefficients.
The two sums run over all labels, including those outside a given group.
The active mass at a leaf is the total of its current group. -/
open Set MeasureTheory Real
open scoped Matrix.Norms.Operator ContDiff
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem cut_measurable {γ H : ℝ} {ι : Type*} [Fintype ι] {p : ℝ → ι → ι → ℝ}
    {m : ℝ → ι → ℝ} (hg : 1 < γ)
    (hp : ∀ i j, ContDiff ℝ ∞ (fun t => p t i j))
    (hm : ∀ i, ContinuousOn (fun t => m t i) (Icc 0 H)) :
    AEStronglyMeasurable (cutSpeedSum γ p m) (volume.restrict (Ioo 0 H)) ∧
    AEStronglyMeasurable (cutGapSum γ p m) (volume.restrict (Ioo 0 H)) := by
  let μ := volume.restrict (Ioo (0:ℝ) H)
  have h (i) : AEMeasurable (fun t => m t i) μ :=
    ((hm i).mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo
  have hx (i) : AEMeasurable (fun t => blendMass (p t) (m t) i) μ :=
    Finset.aemeasurable_fun_sum _ fun j _ => (hp i j).continuous.aemeasurable.mul (h j)
  have hd (i) : AEMeasurable (fun t => ∑ j, deriv (fun s => p s i j) t * m t j) μ :=
    Finset.aemeasurable_fun_sum _ fun j _ =>
      ((hp i j).continuous_deriv (by simp)).aemeasurable.mul (h j)
  have ha (i) : AEMeasurable (fun t => activeMass (p t) (m t) i) μ := by
    apply Finset.aemeasurable_fun_sum
    intro j _
    exact (h j).indicator (measurableSet_lt measurable_const (hp i j).continuous.measurable)
  let _ : MeasurableSpace GasMatrix := borel GasMatrix
  let _ : BorelSpace GasMatrix := ⟨rfl⟩
  have hv := shockField_smooth hg (-1)
  constructor
  · unfold cutSpeedSum
    simp_rw [fun i t => cut_speed_deriv hg (p := p) (m t) i t
      (fun j => (hp i j).differentiable (by simp) _)]
    apply AEMeasurable.aestronglyMeasurable
    apply Finset.aemeasurable_fun_sum
    intro i _
    exact (h i).mul ((hd i).smul
      ((hv.continuous_deriv (by simp)).measurable.comp_aemeasurable (hx i))).norm
  · unfold cutGapSum
    apply AEMeasurable.aestronglyMeasurable
    apply Finset.aemeasurable_fun_sum
    intro i _
    exact (h i).mul ((hv.continuous.measurable.comp_aemeasurable (hx i)).sub
      (hv.continuous.measurable.comp_aemeasurable (ha i))).norm


theorem cut_bound {γ : ℝ} {H₀ : ℝ → ℝ} (hg : 1 < γ) (hc : IsCutProfile H₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 0 < w → ∀ V H : ℝ, 2*V ≤ 1 → 0 ≤ H →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (gap : ι → ι → ℝ)
      (F : TrialBand ι .a H), F.total H ≤ 2*V →
    let p := cutArray H₀ w gap
    let m := fun t i => F.m i t
    IntegrableOn (cutSpeedSum γ p m) (Ioo 0 H) ∧
    (∫ t in Ioo 0 H, cutSpeedSum γ p m t) ≤ C*V^3 ∧
    IntegrableOn (cutGapSum γ p m) (Ioo 0 H) ∧
    (∫ t in Ioo 0 H, cutGapSum γ p m t) ≤ C*√w*V^3 := by
  obtain ⟨C,hC,h⟩ := cut_integral hg hc
  refine ⟨C,hC,?_⟩
  intro w hw V H hv hh ι inst dec gap F hf p m
  have ht := F.running (right_mem_Icc.mpr hh)
  have hd (i j : ι) : ContDiff ℝ ∞ (fun t => p t i j) := by
    by_cases he : i = j
    · simp only [p,cutArray,ite_eq_left he]
      exact contDiff_const
    simp only [p,cutArray,ite_eq_right he]
    exact cutWeight_smooth hc w (gap i j)
  obtain ⟨h₁,h₂⟩ := cut_measurable (H := H) (m := m) hg hd F.cont
  exact h w hw V H hv gap m (fun i => runningMass (F.m i) H)
    (fun i => (ht i).1) hf (fun t ht' i =>
      ⟨F.pos i t (Ioo_subset_Icc_self ht'),(ht i).2 _ (Ioo_subset_Icc_self ht')⟩) h₁ h₂

end Glass
