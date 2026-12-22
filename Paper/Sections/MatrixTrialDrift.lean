import Paper.Sections.TrialEntropyWeak
import Paper.Sections.TrialModulus
import Paper.Sections.TrialBound

/-! §9.3. Transfer the matrix time modulus to the conserved state.
All constants precede the mesh, trajectory and finite label type. -/
open Set MeasureTheory Filter Metric
open scoped Matrix.Norms.Operator Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V J B K : ℝ} {p : State} {U : Path} {ι : Type} [Fintype ι]
    {A : ℝ → GasMatrix} {q : ℝ → ι → ℝ → ℝ} {c : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix}

theorem matrix_trial_drift (sys : TrialSystem γ H V J p U A q c R)
    (hs : 2*V ≤ 1/2) (hK : 0 < K) (hb : ∀ M, LabelField γ M → ‖M‖ ≤ K)
    (hB : 0 ≤ B) (hz : ∀ t ∈ Icc 0 H, ∀ x, ‖trialZ γ U t x‖ ≤ B)
    (ha : ∀ᵐ x ∂dx 1, AbsolutelyContinuousOnInterval (fun t => trialZ γ U t x) 0 H)
    (hi : IntegrableOn (fun z => ‖trialPhi q c R z.1 z.2‖) (strip 1 H))
    (he : IntegrableOn (fun z => ‖compatError (trialZ γ U) (trialPhi q c R) z.1 z.2‖) (strip 1 H)) :
    ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H,
    (∫ x, ‖trialZ γ U t x - trialZ γ U s x‖ ∂dx 1) ≤ B*(4*K*V)*|t-s| +
      B*(∫ z in strip 1 H, ‖compatError (trialZ γ U) (trialPhi q c R) z.1 z.2‖) := by
  let Z := trialZ γ U
  let Φ := trialPhi q c R
  let E := compatError Z Φ
  have hcont (t) (ht : t ∈ Icc 0 H) : Continuous (Z t) :=
    continuous_iff_continuousAt.mpr fun x => (sys.spatial t ht x).continuousAt
  refine trial_modulus (Z := Z) (R := fun t x => B*‖Φ t x‖) (E := fun t x => B*‖E t x‖)
    ha (fun t ht => ((hcont t ht).integrableOn_Icc).mono_set Ioo_subset_Icc_self)
    (hi.const_mul B) (he.const_mul B) (Eventually.of_forall fun _ => mul_nonneg hB (norm_nonneg _))
    ?_ ?_ (by rw [integral_const_mul])
  · apply ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    rintro ⟨t,x⟩ ht
    have hu : IsUnit (Z t x) := gasMatrix_isUnit _ _ _ _
    have hm := hz t (Ioo_subset_Icc_self ht.1) x
    have h : deriv (fun t => Z t x) t = E t x * Z t x - Z t x * Φ t x := by
      unfold E compatError
      rw [mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
        mul_one,add_sub_cancel_right]
      rfl
    change ‖deriv (fun t => Z t x) t‖ ≤ B*‖Φ t x‖ + B*‖E t x‖
    rw [h,add_comm]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
      ((norm_mul_le _ _).trans ?_))
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)
  · apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    obtain ⟨_,hf,hl⟩ := mixPhi_integral (q t) (c t) (R t) (fun i => (sys.density t ht' i).1)
      (fun i => (sys.density t ht' i).2.1) (fun i => (sys.density t ht' i).2.2)
      (sys.speed t ht') hK (sys.fields hs hb t ht') (sys.mass t ht')
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral hf.norm
      (Eventually.of_forall fun _ => norm_nonneg _)).trans hl) hB

end Glass
