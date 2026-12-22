import MotionParam12
import Mathlib.Topology.MetricSpace.Contracting

/-! The mean equation with a parameter. Use the sup norm on paths
into a fixed closed ball. The parameter exceptional set may vary. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal Classical Topology
namespace Glass.Reverse12.Weighted.RateMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000

variable {X E : Type} [TopologicalSpace X] [FirstCountableTopology X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H ρ b k : ℝ} {p : E}

abbrev MeanPath (p : E) (ρ H : ℝ) := C(↥(Icc (0:ℝ) H),↥(closedBall p ρ))

def readMean (hH : 0 ≤ H) (A : MeanPath p ρ H) (t : ℝ) : E :=
  A (projIcc 0 H hH t)

structure Volterra (p : E) (ρ H b k : ℝ) (f : X → ℝ → E → E) : Prop where
  radius : 0 ≤ ρ
  size : 0 ≤ b
  constant : 0 ≤ k
  move : b*H ≤ ρ
  factor : k*H ≤ 1/2
  bounded : ∀ v s z, z ∈ closedBall p ρ → ‖f v s z‖ ≤ b
  lip : ∀ v s z, z ∈ closedBall p ρ → ∀ y, y ∈ closedBall p ρ →
    ‖f v s z - f v s y‖ ≤ k * ‖z - y‖
  measurable : ∀ v (A : ℝ → E), Continuous A → (∀ s, A s ∈ closedBall p ρ) →
    StronglyMeasurable (fun s => f v s (A s))
  stable : ∀ v (A : ℝ → E), Continuous A → (∀ s, A s ∈ closedBall p ρ) →
    ∀ᵐ s, ContinuousAt (fun u => f u s (A s)) v

namespace Volterra
variable {f : X → ℝ → E → E} (h : Volterra p ρ H b k f) (hH : 0 ≤ H)
    (A : MeanPath p ρ H)

omit [NormedSpace ℝ E] in
theorem read_cont : Continuous (readMean hH A) :=
  continuous_subtype_val.comp (A.continuous.comp continuous_projIcc)

def rate (f : X → ℝ → E → E) (hH : 0 ≤ H) (A : MeanPath p ρ H) (v : X) (t : ℝ) :=
  f v t (readMean hH A t)

include h

omit [FirstCountableTopology X] [NormedSpace ℝ E] in
theorem rate_bound (v : X) (t : ℝ) : ‖rate f hH A v t‖ ≤ b :=
  h.bounded v t _ (A _).property

omit [FirstCountableTopology X] [NormedSpace ℝ E] in
theorem rate_integrable (v : X) (s t : ℝ) :
    IntervalIntegrable (rate f hH A v) volume s t := by
  rw [intervalIntegrable_iff]
  refine (integrableOn_const (measure_Ioc_lt_top (μ := volume)).ne (C := b)).mono'
    (h.measurable v _ (read_cont hH A) (fun _ => (A _).property)).aestronglyMeasurable ?_
  exact ae_of_all _ (h.rate_bound hH A v)

omit [FirstCountableTopology X] in
theorem rate_lip (v : X) :
    LipschitzWith ⟨b,h.size⟩ (fun t => p + ∫ x in (0:ℝ)..t, rate f hH A v x) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [dist_eq_norm_sub,add_sub_add_left_eq_sub,intervalIntegral.integral_interval_sub_left
    (h.rate_integrable hH A v 0 s) (h.rate_integrable hH A v 0 t),Real.dist_eq]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun x _ => h.rate_bound hH A v x)

theorem integral_joint :
    Continuous (fun z : X × ℝ => p + ∫ t in (0:ℝ)..z.2, rate f hH A z.1 t) := by
  apply continuous_prod_of_continuous_lipschitzWith' _ ⟨b,h.size⟩ (h.rate_lip hH A)
  intro x
  apply continuous_const.add
  rw [continuous_iff_continuousAt]
  intro v
  refine intervalIntegral.continuousAt_of_dominated_interval
    (Eventually.of_forall fun u =>
      (h.measurable u _ (read_cont hH A) (fun _ => (A _).property)).aestronglyMeasurable)
    (Eventually.of_forall fun u => ae_of_all _ fun t _ => h.rate_bound hH A u t)
    (intervalIntegrable_const (c := b)) ?_
  filter_upwards [h.stable v _ (read_cont hH A) (fun _ => (A _).property)] with t ht
  exact fun _ => ht

omit [FirstCountableTopology X] in
theorem update_mem (v : X) (t : ↥(Icc (0:ℝ) H)) :
    p + (∫ s in (0:ℝ)..(t:ℝ), rate f hH A v s) ∈ closedBall p ρ := by
  rw [mem_closedBall,dist_eq_norm_sub,add_sub_cancel_left]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun x _ => h.rate_bound hH A v x)).trans ?_
  rw [sub_zero,abs_of_nonneg t.property.1]
  exact (mul_le_mul_of_nonneg_left t.property.2 h.size).trans h.move

def update (h : Volterra p ρ H b k f) (hH : 0 ≤ H) (v : X)
    (A : MeanPath p ρ H) : MeanPath p ρ H :=
  ⟨fun t => ⟨_,h.update_mem hH A v t⟩,
    (((h.rate_lip hH A v).continuous.comp continuous_subtype_val).subtype_mk _)⟩

theorem update_continuous : Continuous (fun v => h.update hH v A) := by
  let U : C(X × ↥(Icc (0:ℝ) H),↥(closedBall p ρ)) :=
    ⟨fun z => ⟨_,h.update_mem hH A z.1 z.2⟩,
      ((h.integral_joint hH A).comp' (f := fun z : X × ↥(Icc (0:ℝ) H) =>
        (z.1,(z.2:ℝ))) (by fun_prop)).subtype_mk _⟩
  exact U.curry.continuous

omit [FirstCountableTopology X] in
theorem contraction (v : X) : ContractingWith (1/2:ℝ≥0) (h.update hH v) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro A B
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  rw [Subtype.dist_eq,dist_eq_norm_sub,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  change ‖(p + ∫ s in (0:ℝ)..(t:ℝ), rate f hH A v s) -
      (p + ∫ s in (0:ℝ)..(t:ℝ), rate f hH B v s)‖ ≤ _
  rw [add_sub_add_left_eq_sub,← intervalIntegral.integral_sub
    (h.rate_integrable hH A v 0 t) (h.rate_integrable hH B v 0 t)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := k*dist A B) ?_).trans ?_
  · intro s _
    apply (h.lip v s _ (A (projIcc 0 H hH s)).property _ (B (projIcc 0 H hH s)).property).trans
    apply mul_le_mul_of_nonneg_left _ h.constant
    rw [← dist_eq_norm,← Subtype.dist_eq]
    exact ContinuousMap.dist_apply_le_dist _
  rw [sub_zero,abs_of_nonneg t.property.1,mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left t.property.2 h.constant).trans h.factor) dist_nonneg

theorem solve [CompleteSpace E] (hH : 0 ≤ H) :
    ∃ U : C(X,MeanPath p ρ H), ∀ v, h.update hH v (U v) = U v ∧
      ∀ B, h.update hH v B = B → B = U v := by
  let : Nonempty (MeanPath p ρ H) :=
    ⟨ContinuousMap.const _ (⟨p,mem_closedBall_self h.radius⟩ : ↥(closedBall p ρ))⟩
  let : CompleteSpace ↥(closedBall p ρ) := isClosed_closedBall.completeSpace_coe
  let U := fun v => (h.contraction hH v).fixedPoint (h.update hH v)
  have hu (v : X) : h.update hH v (U v) = U v := (h.contraction hH v).fixedPoint_isFixedPt
  have hU : Continuous U := by
    rw [continuous_iff_continuousAt]
    intro v
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    let c : ℝ := 1 - ((1/2:ℝ≥0):ℝ)
    have ht : Tendsto (fun b => dist (U v) (h.update hH b (U v)) / c) (𝓝 v) (𝓝 0) := by
      simpa only [hu,dist_self,zero_div] using
        (((continuous_const (y := U v)).dist (h.update_continuous hH (U v))).div_const c).tendsto v
    refine squeeze_zero (fun _ => dist_nonneg) (fun b => ?_) ht
    rw [dist_comm]
    exact (h.contraction hH b).dist_fixedPoint_le (U v)
  exact ⟨⟨U,hU⟩,fun v => ⟨hu v,fun _ he => (h.contraction hH v).fixedPoint_unique he⟩⟩

end Volterra
end Glass.Reverse12.Weighted.RateMap

