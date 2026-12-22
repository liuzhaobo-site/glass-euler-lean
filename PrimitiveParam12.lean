import MotionParam12

/-! Joint primitive with moving limits for all the actual acoustic velocities. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x h B : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ}


variable {J : Finset (Fin L)} {M : Schedule H N S J}

namespace RateMap
open LeafTable Metric
open scoped NNReal


variable {a b δ : ℝ}


variable {X : Type} [TopologicalSpace X]
    {G : X → MeshRun (Fin L) κ ν N n H} {ι : Type} {i : SpeedBand}
    {A : X → TrialBand ι i H} {Z : X → ℝ → GasMatrix}



variable {ρ d C K D : ℝ} {u : X → ℝ → SliceState L κ ν}
    {Y : ν → ℝ} {Z₀ : X → Fin L → ℝ}


section Primitive
variable {f : X → ℝ → ℝ} (hm : ∀ v, Measurable (f v))
    (hb : ∀ v t, |f v t| ≤ 3/2)
    (hc : ∀ v, ∀ᵐ z ∂plane, ContinuousAt (fun b => f b z.1) v)
include hm hb

omit [TopologicalSpace X] in
theorem primitive_integrable (v : X) (s t : ℝ) :
    IntervalIntegrable (f v) volume s t := by
  rw [intervalIntegrable_iff]
  refine (integrableOn_const (measure_Ioc_lt_top (μ := volume)).ne (C := (3/2:ℝ))).mono'
    (hm v).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hb v x

omit [TopologicalSpace X] in
theorem primitive_lip (v : X) (y τ : ℝ) :
    LipschitzWith (3/2) (fun t => y + ∫ x in τ..t, f v x) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [dist_eq_norm_sub,add_sub_add_left_eq_sub,intervalIntegral.integral_interval_sub_left
    (primitive_integrable hm hb v τ s) (primitive_integrable hm hb v τ t),Real.dist_eq]
  simpa only [NNReal.coe_div,NNReal.coe_ofNat] using
    intervalIntegral.norm_integral_le_of_norm_le_const (f := f v) (a := t) (b := s)
      (C := 3/2) (fun x _ => by simpa only [Real.norm_eq_abs] using hb v x)

include hc in
theorem primitive_joint [FirstCountableTopology X] :
    Continuous (fun z : X × ℝ => ∫ t in (0:ℝ)..z.2, f z.1 t) := by
  apply continuous_prod_of_continuous_lipschitzWith' _ (3/2)
  · intro v
    simpa only [zero_add] using primitive_lip hm hb v 0 0
  intro x
  rw [continuous_iff_continuousAt]
  intro v
  refine intervalIntegral.continuousAt_of_dominated_interval
    (Eventually.of_forall fun b => (hm b).aestronglyMeasurable)
    (Eventually.of_forall fun b => ae_of_all _ fun t _ => ?_)
    (intervalIntegrable_const (c := (3/2:ℝ))) ?_
  · simpa only [Real.norm_eq_abs] using hb b t
  filter_upwards [Measure.ae_ae_of_ae_prod (hc v)] with t ht
  intro _
  exact ht.exists.choose_spec

include hc in
theorem integral_paths [FirstCountableTopology X] {y τ : X → ℝ}
    (hy : Continuous y) (ht : Continuous τ) :
    ∃ U : C(X,C(↥(Icc (0:ℝ) H),ℝ)), ∀ v t,
      U v t = y v + ∫ s in τ v..(t:ℝ), f v s := by
  have h := primitive_joint hm hb hc
  have h₁ := h.comp' (f := fun p : X × ↥(Icc (0:ℝ) H) => (p.1,(p.2:ℝ))) (by fun_prop)
  have h₂ := h.comp' (f := fun p : X × ↥(Icc (0:ℝ) H) => (p.1,τ p.1)) (by fun_prop)
  let U : C(X × ↥(Icc (0:ℝ) H),ℝ) := ⟨_,(hy.comp continuous_fst).add (h₁.sub h₂)⟩
  refine ⟨U.curry,fun v t => ?_⟩
  exact congrArg (y v + ·) (intervalIntegral.integral_interval_sub_left
    (primitive_integrable hm hb v 0 t) (primitive_integrable hm hb v 0 (τ v)))

end Primitive

theorem Domain.paths [FirstCountableTopology X] (g : Domain γ ρ d u)
    (hr : SpeedRange γ ρ d C K D) (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) (hw : 0 < w)
    (hz : Continuous Z₀) (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ)
    (e : Labels (Fin L) κ ν) {y σ : X → ℝ} (hy : Continuous y) (ht : Continuous σ) :
    ∃ U : C(X,C(↥(Icc (0:ℝ) H),ℝ)), ∀ v t,
      U v t = y v + ∫ s in σ v..(t:ℝ), activeSpeed γ H₀ φ w Z₀ Y S τ u v s e := by
  apply integral_paths (f := fun v t => activeSpeed γ H₀ φ w Z₀ Y S τ u v t e)
    (fun v => g.measurable hr hg hc hφ hw Z₀ Y S τ v e) ?_
    (fun v => g.velocity hr hg hc hφ hw hz Y S τ v e) hy ht
  intro v t
  exact hr.velocity_bound hg hc hφ hw (Z₀ v) Y S τ t (pattern H₀ w (Z₀ v) t)
    t (u v t) (g.small v t) (g.anchor v t) e




end RateMap
end Glass.Reverse12.Weighted

