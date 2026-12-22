import ParamTrace12

/-! Terminal samples are continuous under L¹ convergence on a common
small physical ball. No control of the pointwise representatives is used. -/
noncomputable section
open Set MeasureTheory Filter Metric Real
open scoped Topology ContDiff ENNReal
namespace Glass.Green12.Controlled
open New12 New12.Trains Relay12 IncidentStrip12
variable {γ ρ : ℝ} {A : Type*} [TopologicalSpace A] {n : ℕ} {p : A → Profile}

theorem mid_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {q : State → E} (hn : 0 < n) (hρ : 0 ≤ ρ)
    (hs : closedBall (reference γ) ρ ⊆ {u | Physical γ u})
    (hp : ∀ a, Near 1 (reference γ) ρ (p a)) (hc : ContinuousL1 p)
    (hm : Measurable q) (hq : ContDiffOn ℝ 1 q {u | Physical γ u}) :
    Continuous (fun a => midSamples n (q ∘ p a)) := by
  have : IsFiniteMeasure (dx 1) := by unfold dx; infer_instance
  have hk := isCompact_closedBall (reference γ) ρ
  obtain ⟨K,hK⟩ := (hq.mono hs).exists_lipschitzOnWith (by decide) (convex_closedBall _ _) hk
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn (hq.continuousOn.mono hs)
  have hmem (a : A) : ∀ᵐ x ∂dx 1, p a x ∈ closedBall (reference γ) ρ := by
    simpa only [mem_closedBall,dist_eq_norm_sub] using near_ae hρ (hp a)
  have hi (a : A) : Integrable (q ∘ p a) (dx 1) :=
    (integrable_const M).mono' (hm.comp_aemeasurable (hp a).1.aemeasurable).aestronglyMeasurable
      ((hmem a).mono fun _ hx => hM _ hx)
  let C := 2*((n+1:ℕ):ℝ)*(K:ℝ)
  have hC : 0 ≤ C := by unfold C; positivity
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.2
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd : 0 < ε/(C+1) := by positivity
  filter_upwards [hc a _ hd] with z hz
  rw [dist_comm,dist_eq_norm_sub]
  refine (midMean_l1 (by omega) i.isLt (hi a) (hi z)).trans_lt ?_
  have h₁ : (∫ x, ‖q (p a x)-q (p z x)‖ ∂dx 1) ≤ (K:ℝ)*l1 1 (p a) (p z) := by
    rw [l1,← integral_const_mul]
    refine integral_mono_ae ((hi a).sub (hi z)).norm
      ((((hp a).1.sub (hp z).1).norm).const_mul _) ?_
    filter_upwards [hmem a,hmem z] with x hx hy using hK.norm_sub_le hx hy
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*((n+1:ℕ):ℝ))).trans_lt ?_
  rw [← mul_assoc]
  change C*l1 1 (p a) (p z) < ε
  exact (mul_le_mul_of_nonneg_left hz hC).trans_lt
    ((mul_lt_mul_of_pos_right (lt_add_one C) hd).trans_eq
      (mul_div_cancel₀ ε (by positivity : C+1 ≠ 0)))

theorem samples_continuous (hg : 1 < γ) (hn : 0 < n) (hρ : 0 ≤ ρ)
    (hs : closedBall (reference γ) ρ ⊆ {u | Physical γ u})
    (hp : ∀ a, Near 1 (reference γ) ρ (p a)) (hc : ContinuousL1 p) :
    Continuous (fun a => pairs n γ (p a)) ∧
    Continuous (fun a => IncidentStrip12.ent n γ (p a)) := by
  refine ⟨mid_continuous (q := fun u => (log (pressure γ u),u 1)) hn hρ hs hp hc ?_ ?_,
    mid_continuous hn hρ hs hp hc (entropy_measurable γ) ((entropy_smooth hg).of_le (by decide))⟩
  · have he (i : Fin 3) : Measurable (fun u : State => u i) :=
      (EuclideanSpace.proj i : State →L[ℝ] ℝ).continuous.measurable
    have h : Measurable (pressure γ) :=
      (measurable_const.div (he 0)).mul ((he 2).sub (((he 1).pow_const 2).div_const 2))
    exact h.log.prodMk (he 1)
  · exact (((pressure_smooth γ).log (fun _ h => h.2.ne')).of_le (by decide)).prodMk
      (EuclideanSpace.proj 1 : State →L[ℝ] ℝ).contDiff.contDiffOn

end Glass.Green12.Controlled
