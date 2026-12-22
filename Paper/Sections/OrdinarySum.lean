import Paper.Sections.OrdinaryLaunchWindow

/-! §9.3. Exchange the spatial integral and the ordinary-label sum.
A restricted integral over the physical interval is allowed as well. -/
noncomputable section
open MeasureTheory Filter Set Real Function
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ} {p : State}

def ordinarySum (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (S : Finset κ)
    (U : Set ℝ) (t : ℝ) :=
  ∑ i ∈ Sᶜ, ∫ x in U, F.d.labelDensity t x i *
    ‖trialZ γ F.U t x - trialZ γ F.U t (F.d.X i t)‖

theorem ordinary_sum_integral (hH : 0 ≤ H)
    (hm : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (hi : Integrable (uncurry (ordinaryDisplacement γ F S))
      ((volume.restrict (Icc 0 H)).prod volume)) (U : Set ℝ) :
    IntegrableOn (ordinarySum γ F S U) (Icc 0 H) ∧
    (∫ t in (0:ℝ)..H, ordinarySum γ F S U t) ≤
      ∫ t in (0:ℝ)..H, ∫ x, ordinaryDisplacement γ F S t x := by
  have he : ∀ᵐ t ∂volume.restrict (Icc 0 H), ordinarySum γ F S U t =
      ∫ x in U, ordinaryDisplacement γ F S t x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hi.prod_right_ae] with t ht hi'
    have hc : Continuous (trialZ γ F.U t) := continuous_iff_continuousAt.mpr
      fun z => (hm.spatial t ht z).continuousAt
    change Integrable (ordinaryDisplacement γ F S t) at hi'
    unfold ordinarySum ordinaryDisplacement
    symm
    apply integral_finsetSum
    intro i hmem
    have hq := (F.d.label_spec ht i).1
    refine hi'.integrableOn.integrable.mono'
      (hq.mul (hc.sub continuous_const).norm).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (F.d.density_pos ht x i) (norm_nonneg _))]
    exact Finset.single_le_sum (f := fun j => F.d.labelDensity t x j *
      ‖trialZ γ F.U t x - trialZ γ F.U t (F.d.X j t)‖)
      (fun j _ => mul_nonneg (F.d.density_pos ht x j) (norm_nonneg _)) hmem
  have hr : Integrable (uncurry (ordinaryDisplacement γ F S))
      ((volume.restrict (Icc 0 H)).prod (volume.restrict U)) := by
    exact hi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hu : IntegrableOn (ordinarySum γ F S U) (Icc 0 H) :=
    hr.integral_prod_left.congr (he.mono fun _ h => h.symm)
  refine ⟨hu,?_⟩
  rw [intervalIntegral.integral_of_le hH,intervalIntegral.integral_of_le hH,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
  apply integral_mono_ae hu hi.integral_prod_left
  filter_upwards [ae_restrict_mem measurableSet_Icc,he,hi.prod_right_ae] with t ht he' hi'
  rw [he']
  exact setIntegral_le_integral hi' (Eventually.of_forall
    (fun x => Finset.sum_nonneg fun i _ => mul_nonneg (F.d.density_pos ht x i) (norm_nonneg _)))

end Glass
