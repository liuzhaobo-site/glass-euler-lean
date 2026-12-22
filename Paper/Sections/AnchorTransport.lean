import Paper.Sections.AnchorMove
import Mathlib.MeasureTheory.Integral.Prod

/-! §9.3. Transport indexed by a measure space. Each signed matrix
contribution moves from one abscissa to another, possibly outside (0,1). -/
open Set MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {a b : α → ℝ} {M : α → GasMatrix}

theorem anchor_transport_slice (ha : Measurable a) (hb : Measurable b)
    (hm : Integrable M ν) (x : ℝ) :
    Integrable (fun i => anchorMove (a i) (b i) (M i) x) ν := by
  have h := (hm.indicator (measurableSet_le ha (measurable_const (a := x)))).sub
    (hm.indicator (measurableSet_le hb (measurable_const (a := x))))
  apply h.congr
  exact ae_of_all _ (fun i => by simp [anchorMove,indicator])

variable [SFinite ν]

theorem anchor_transport_prod (ha : Measurable a) (hb : Measurable b)
    (hm : Integrable M ν) :
    Integrable (fun z : ℝ × α => anchorMove (a z.2) (b z.2) (M z.2) z.1)
      ((volume.restrict (Ioo (0:ℝ) 1)).prod ν) := by
  have hi := hm.comp_snd (volume.restrict (Ioo (0:ℝ) 1))
  have h := (hi.indicator (measurableSet_le (ha.comp measurable_snd) measurable_fst)).sub
    (hi.indicator (measurableSet_le (hb.comp measurable_snd) measurable_fst))
  apply h.congr
  exact ae_of_all _ (fun z => by simp [anchorMove,indicator])

theorem anchor_transport (ha : Measurable a) (hb : Measurable b)
    (hm : Integrable M ν) (hc : Integrable (fun i => |a i-b i| * ‖M i‖) ν) :
    let P := fun x => ∫ i, anchorMove (a i) (b i) (M i) x ∂ν
    IntegrableOn P (Ioo 0 1) ∧
    (∫ x in Ioo (0:ℝ) 1, ‖P x‖) ≤ ∫ i, |a i-b i| * ‖M i‖ ∂ν := by
  intro P
  have hi := anchor_transport_prod ha hb hm
  have hp : IntegrableOn P (Ioo 0 1) := hi.integral_prod_left
  refine ⟨hp,?_⟩
  calc
    _ ≤ ∫ x in Ioo (0:ℝ) 1, ∫ i, ‖anchorMove (a i) (b i) (M i) x‖ ∂ν :=
      integral_mono hp.norm hi.norm.integral_prod_left
        (fun _ => norm_integral_le_integral_norm _)
    _ = ∫ i, (∫ x in Ioo (0:ℝ) 1, ‖anchorMove (a i) (b i) (M i) x‖) ∂ν :=
      integral_integral_swap (f := fun x i => ‖anchorMove (a i) (b i) (M i) x‖) hi.norm
    _ ≤ _ := integral_mono hi.norm.integral_prod_right hc (fun i => anchor_move_single _ _ _)

variable {Z E : ℝ → GasMatrix} {A : GasMatrix} {B : ℝ}

theorem compat_transport (hz : IntegrableOn Z (Ioo 0 1))
    (he : IntegrableOn (fun y => E y * Z y) (Ioo 0 1))
    (hzero : (∫ y in Ioo (0:ℝ) 1, E y * Z y) = 0)
    (hmean : (∫ y in Ioo (0:ℝ) 1, Z y) = A) (hu : IsUnit A)
    (hZ : ∀ y ∈ Ioo (0:ℝ) 1, ‖Z y‖ ≤ B) (hA : ‖A⁻¹‖ ≤ B)
    (hi : IntegrableOn E (Ioo 0 1))
    (ha : Measurable a) (hb : Measurable b) (hm : Integrable M ν)
    (hc : Integrable (fun i => |a i-b i| * ‖M i‖) ν)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, E x - E y =
      (∫ i, anchorMove (a i) (b i) (M i) x ∂ν) -
      (∫ i, anchorMove (a i) (b i) (M i) y ∂ν)) :
    (∫ x in Ioo (0:ℝ) 1, ‖E x‖) ≤ 2*B^2 * ∫ i, |a i-b i| * ‖M i‖ ∂ν := by
  obtain ⟨hp,h⟩ := anchor_transport ha hb hm hc
  exact (compat_anchor_l1 hz he hzero hmean hu hZ hA hi hp hd).trans
    (mul_le_mul_of_nonneg_left h (by positivity))

theorem anchor_transport_distance {d : ℝ} (ha : Measurable a) (hb : Measurable b)
    (hm : Integrable M ν) (hd : ∀ᵐ i ∂ν, |a i-b i| ≤ d) :
    let P := fun x => ∫ i, anchorMove (a i) (b i) (M i) x ∂ν
    IntegrableOn P (Ioo 0 1) ∧
    (∫ x in Ioo (0:ℝ) 1, ‖P x‖) ≤ d * ∫ i, ‖M i‖ ∂ν := by
  have hl := hd.mono fun i hi => mul_le_mul_of_nonneg_right hi (norm_nonneg (M i))
  have hc : Integrable (fun i => |a i-b i| * ‖M i‖) ν := by
    refine (hm.norm.const_mul d).mono'
      (((continuous_abs.measurable.comp (ha.sub hb)).aestronglyMeasurable).mul hm.norm.aestronglyMeasurable) ?_
    filter_upwards [hl] with i hi
    simpa only [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))] using hi
  obtain ⟨hp,h⟩ := anchor_transport ha hb hm hc
  exact ⟨hp,h.trans ((integral_mono_ae hc (hm.norm.const_mul d) hl).trans_eq
    (integral_const_mul d _))⟩

end Glass
