import Paper.Sections.GroupCorrection
import Paper.Sections.TrialEntropyWeak

/-! §7.4. The membership test at each time is applied to a finite sum
on the fixed set of labels. Masses are frozen only inside the derivative. -/
noncomputable section
open MeasureTheory Set
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

local instance correctionMatrixSpace : MeasurableSpace GasMatrix := borel GasMatrix
local instance correctionMatrixBorel : BorelSpace GasMatrix := ⟨rfl⟩

variable {N : ℕ} {H : ℝ}

private theorem measurable_group_sum {E : Type} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {H₀ : ℝ → ℝ} (hc : IsCutProfile H₀) (w : ℝ) (Y : Fin N → ℝ) (l : Fin N)
    (f : ℝ → Fin N → E) (hf : ∀ i, Measurable (fun t => f t i)) :
    Measurable (fun t => ∑ i : groupClass H₀ w Y t l, f t i.val) := by
  let p := groupWeight H₀ w Y
  have he (t : ℝ) : (∑ i : groupClass H₀ w Y t l, f t i.val) =
      ∑ i, if 0 < p t l i then f t i else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun i => by simp [p]) (f t)).symm
  simp_rw [he]
  exact Finset.measurable_fun_sum _ fun i _ =>
    Measurable.ite (measurableSet_lt measurable_const
      (groupWeight_smooth hc w Y l i).continuous.measurable) (hf i) measurable_const

private theorem correction_inverse_measurable :
    Measurable (fun Z : GasMatrix => Z⁻¹) := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv]
  have hd : Continuous (fun Z : GasMatrix => Z.det) := continuous_id.matrix_det
  have ha : Continuous (fun Z : GasMatrix => Z.adjugate) := continuous_id.matrix_adjugate
  exact hd.measurable.inv.smul ha.measurable

theorem group_correction_measurable (a : TrialBand (Fin N) .a H) (U : Path)
    (γ : ℝ) (H₀ : ℝ → ℝ) (w : ℝ) (l : Fin N)
    (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hz : Measurable (Function.uncurry (trialZ γ U)))
    (hm : ∀ i, Measurable (a.m i)) (hx : ∀ i, Measurable (a.X i)) :
    Measurable (fun t => groupCorrection γ a U H₀ w t l) := by
  let Y := fun i => a.X i 0
  let p := groupWeight H₀ w Y
  let m := fun t i => a.m i t
  let D := fun t i => deriv (fun s => shockField γ (-1) (blendMass (p s) (m t) i)) t
  have hd (i : Fin N) : Measurable (fun t => D t i) := by
    have hp := groupWeight_smooth hc w Y
    have hb : Measurable (fun t => blendMass (p t) (m t) i) :=
      Finset.measurable_fun_sum _ fun j _ => (hp i j).continuous.measurable.mul (hm j)
    have hv : Measurable (fun t => ∑ j, deriv (fun s => p s i j) t * m t j) :=
      Finset.measurable_fun_sum _ fun j _ =>
        ((hp i j).continuous_deriv (by simp)).measurable.mul (hm j)
    unfold D
    simp_rw [fun t => cut_speed_deriv hg (p := p) (m t) i t
      (fun j => (hp i j).differentiable (by simp) _)]
    exact hv.smul (((shockField_smooth hg (-1)).continuous_deriv (by simp)).measurable.comp hb)
  let Z := trialZ γ U
  let F := fun t i => ∫ x, a.labelDensity t x i • (Z t x * D t i * (Z t x)⁻¹)
  have hf (i : Fin N) : Measurable (fun t => F t i) := by
    have hq : Measurable (fun z : ℝ × ℝ => a.labelDensity z.1 z.2 i) :=
      ((hm i).comp measurable_fst).mul
        ((a.shape i).measurable.comp (measurable_snd.sub ((hx i).comp measurable_fst)))
    have hu := hq.smul ((hz.mul ((hd i).comp measurable_fst)).mul
      (correction_inverse_measurable.comp hz))
    exact (hu.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  exact (measurable_group_sum hc w Y l m hm).inv.smul
    (measurable_group_sum hc w Y l F hf)

end Glass
