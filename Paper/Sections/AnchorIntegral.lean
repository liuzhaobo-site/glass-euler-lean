import Paper.Sections.PrimitiveRules
import Paper.Sections.MeanZero

/-! §9.3. Anchor the compatibility error on each time slice.
Only the scalar cost needs to be integrated in time. -/
open Set MeasureTheory Filter
open scoped Matrix.Norms.Operator NNReal
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem PrimitiveBound.integrable_of_increments {f E : ℝ → GasMatrix} {D : ℝ}
    (hp : PrimitiveBound f D)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, E x - E y = ∫ z in y..x, f z) :
    IntegrableOn E (Ioo 0 1) := by
  obtain ⟨P,hi,_,he⟩ := hp
  have hm : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  refine (hi.integrable.add (integrable_const (E (1/2) - P (1/2)))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h := (hd x hx _ hm).trans (he x hx _ hm).symm
  change P x + (E (1/2) - P (1/2)) = E x
  rw [← sub_add_cancel (E x) (E (1/2)),h]
  abel

private theorem mean_near {Z : ℝ → GasMatrix} {P A : GasMatrix} {r : ℝ}
    (hi : IntegrableOn Z (Ioo 0 1)) (ha : (∫ x in Ioo (0:ℝ) 1, Z x) = A)
    (hz : ∀ x, ‖Z x - P‖ ≤ r) : ‖A - P‖ ≤ r := by
  have hb := norm_setIntegral_le_of_norm_le_const (f := fun x => Z x - P) (C := r)
    (show volume (Ioo (0:ℝ) 1) < ⊤ by simp [Real.volume_Ioo]) (fun x _ => hz x)
  rw [integral_sub hi (integrable_const P),ha,setIntegral_const,
    Real.volume_real_Ioo_of_le zero_le_one,sub_zero,one_smul,mul_one] at hb
  exact hb

private theorem integrate_slices {H K : ℝ} {D : ℝ → ℝ} {E : ℝ → ℝ → GasMatrix}
    (hi : IntegrableOn D (Ioo 0 H))
    (hm : AEStronglyMeasurable (Function.uncurry E) (volume.restrict (strip 1 H)))
    (hb : ∀ᵐ t ∂dx H, IntegrableOn (E t) (Ioo 0 1) ∧
      (∫ x in Ioo (0:ℝ) 1, ‖E t x‖) ≤ K * D t) :
    IntegrableOn (Function.uncurry E) (strip 1 H) ∧
    (∫ z in strip 1 H, ‖E z.1 z.2‖) ≤ K * (∫ t in Ioo 0 H, D t) := by
  unfold dx at hb
  rw [IntegrableOn,Measure.volume_eq_prod,strip,← Measure.prod_restrict]
  rw [Measure.volume_eq_prod,strip,← Measure.prod_restrict] at hm
  have hk := hi.integrable.const_mul K
  have he := (integrable_prod_iff hm).mpr (by
    refine ⟨hb.mono fun _ h => h.1,hk.mono' hm.norm.integral_prod_right' ?_⟩
    filter_upwards [hb] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact ht.2)
  refine ⟨he,?_⟩
  refine (integral_prod _ he.norm).le.trans ?_
  rw [← integral_const_mul]
  exact integral_mono_ae he.norm.integral_prod_left hk (hb.mono fun _ h => h.2)

theorem TrialRun.Valid.compat_aesm {γ H c b : ℝ} {p : State}
    {ι κ ν α : Type} [Fintype ι] [Fintype κ] [Fintype ν] {n : ℕ}
    {F : TrialRun ι κ ν α n H} {J : ℝ≥0} (hv : F.Valid γ p c b)
    (hg : 1 < γ) (hH : 0 ≤ H)
    (hl : ∀ x, LipschitzOnWith J (fun t => trialZ γ F.U t x) (Icc 0 H))
    (hc : ∀ l, AEStronglyMeasurable (fun t => F.v t l) (dx H))
    (hR : ∀ l, AEStronglyMeasurable (fun t => F.R t l) (dx H)) :
    AEStronglyMeasurable (Function.uncurry
      (compatError (trialZ γ F.U) (trialPhi (bandsQ F.a F.d F.k) F.v F.R)))
      (volume.restrict (strip 1 H)) := by
  let Z := Function.uncurry (trialZ γ F.U)
  let K := Icc 0 H ×ˢ Icc (0:ℝ) 1
  have hs : MeasurableSet (strip 1 H) := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : strip 1 H ⊆ K := fun _ h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  have hz : ContinuousOn Z K := continuousOn_prod_of_continuousOn_lipschitzOnWith _ J
    (fun t ht x _ => (hv.motion.spatial t ht x).continuousAt.continuousWithinAt)
    (fun x _ => hl x)
  have hi : ContinuousOn (fun z => (Z z)⁻¹) K := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    intro z h
    have he : IsUnit (Z z) := gasMatrix_isUnit _ _ _ _
    exact (differentiableAt_inverse (𝕜 := ℝ) he).continuousAt.comp_continuousWithinAt (hz z h)
  have hΦ := (hv.motion.mix_integrable hg hc hR).2.aestronglyMeasurable
  exact ((time_measurable_on_strip hH hz).add
    (((hz.mono hsub).aestronglyMeasurable hs).mul hΦ)).mul ((hi.mono hsub).aestronglyMeasurable hs)

theorem anchor_integral {γ H : ℝ} (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {ι κ ν α : Type} [Fintype ι] [Fintype κ] [Fintype ν] {n : ℕ}
      {F : TrialRun ι κ ν α n H} {J : ℝ≥0} {D : ℝ → ℝ},
      F.Valid γ (reference γ) c b →
      (∀ t ∈ Icc 0 H, (∀ l, 0 ≤ F.v t (la l)) ∧ ∀ i, F.v t (ld i) ≤ 0) →
      (∀ x, LipschitzOnWith J (fun t => trialZ γ F.U t x) (Icc 0 H)) →
      IntegrableOn D (Ioo 0 H) →
      let E := compatError (trialZ γ F.U) (trialPhi (bandsQ F.a F.d F.k) F.v F.R)
      AEStronglyMeasurable (Function.uncurry E) (volume.restrict (strip 1 H)) →
      (∀ᵐ t ∂dx H, ∃ f, PrimitiveBound f (D t) ∧
        ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, E t x - E t y = ∫ z in y..x, f z) →
      IntegrableOn (Function.uncurry E) (strip 1 H) ∧
      (∫ z in strip 1 H, ‖E z.1 z.2‖) ≤ K * (∫ t in Ioo 0 H, D t) := by
  have hu : IsUnit (stateMatrix γ (reference γ)) := gasMatrix_isUnit _ _ _ _
  obtain ⟨r,M,hr,_,hM,hinv⟩ := uniform_inverse hu
  obtain ⟨δ,hδ,hz⟩ := trial_matrix_small hg hH (reference γ) hr
  obtain ⟨β,_,hβ,_,hs⟩ := run_system hg hH
  have hM' : 0 < M := one_pos.trans_le hM
  refine ⟨min β (δ/11),2*M^2,by positivity,by positivity,?_⟩
  intro b hb c hc ι κ ν α _ _ _ n F J D hv hsign hl hi E hm hd
  obtain ⟨hβ',hδ'⟩ := le_min_iff.mp hb.2
  have hsys := (hs b ⟨hb.1,hβ'⟩ c hc hv hsign).1
  have hV : 11*b ∈ Icc (0:ℝ) δ := ⟨mul_nonneg (by norm_num) hb.1.le,by linarith⟩
  have hmean := hv.motion.mean_zero hH hl
  apply integrate_slices hi hm
  unfold dx at hmean hd ⊢
  filter_upwards [ae_restrict_mem measurableSet_Ioo,hmean,hd] with t ht he hp
  obtain ⟨f,hp,hf⟩ := hp
  have ht' := Ioo_subset_Icc_self ht
  have hcZ : Continuous (trialZ γ F.U t) :=
    continuous_iff_continuousAt.mpr fun x => (hv.motion.spatial t ht' x).continuousAt
  have hiZ : IntegrableOn (trialZ γ F.U t) (Ioo 0 1) :=
    hcZ.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hZ := hz (11*b) hV hsys t ht'
  have ha := hv.motion.mean t ht'
  have hA := hinv _ (mean_near hiZ ha hZ)
  have hE := hp.integrable_of_increments hf
  exact ⟨hE,hp.anchor hiZ he.2 ha hA.1 (fun x _ => (hinv _ (hZ x)).2.1)
    hA.2.2 hE hf⟩

end Glass
