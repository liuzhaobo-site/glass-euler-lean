import Paper.Sections.InactiveProjection
import Paper.Sections.BandIntegrable

/-! §9.3. The total pointwise projection error is integrable over
the entire spatial line. The mass of its restriction to the physical
strip is bounded by the exactly accounted cell loss. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H C : ℝ} {H₀ φ : ℝ → ℝ} {κ ν : Type} [Fintype κ] [Fintype ν]
    {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {r : Fin (10*N) → ν}

def meshProjection (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ)
    (r : Fin (10*N) → ν) (z : ℝ × ℝ) :=
  ∑ u, projectionTotal (paidRadius γ F r u) (cellCorrection γ F.a F.U H₀ N u) z.1 z.2

theorem meshProjection_nonneg (z : ℝ × ℝ) : 0 ≤ meshProjection γ F H₀ r z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

structure ProjectionIntegral (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ)
    (r : Fin (10*N) → ν) : Prop where
  integrable : Integrable (meshProjection γ F H₀ r) ((dx H).prod volume)
  eq : (∫ z, meshProjection γ F H₀ r z ∂(dx H).prod volume) = meshLoss γ F H₀ r

theorem projection_cell_integrable (hg : 1 < γ) (hp : IsCutProfile H₀) (ho : F.Observables γ)
    (hφ : IsLeafKernel φ) (hC : 0 ≤ C) (r : Fin (10*N) ≃ ν) (u : Fin (10*N))
    (hb : ∀ x ∈ meshCell 0 N u.val, ∀ t ∈ Ioo 0 H, ∀ l,
      ‖cellCorrection γ F.a F.U H₀ N u l t x‖ ≤
        C*F.a.labelDensity t x l*bandCost F.a H₀ φ (meshWidth 0 N) (meshCenter N u) t) :
    Integrable (fun z : ℝ × ℝ => projectionTotal (paidRadius γ F r u)
      (cellCorrection γ F.a F.U H₀ N u) z.1 z.2) ((dx H).prod volume) := by
  let R := paidRadius γ F r u
  let D := cellCorrection γ F.a F.U H₀ N u
  let f := bandCost F.a H₀ φ (meshWidth 0 N) (meshCenter N u)
  have hf : ContinuousOn f (Icc 0 H) := bandCost_continuous F.a hp hφ _ _
  have hQ : ContinuousOn (fun z : ℝ × ℝ => C * f z.1) (Icc 0 H ×ˢ univ) :=
    continuousOn_const.mul (hf.comp continuousOn_fst fun _ hz => hz.1)
  have hm : ((dx H).prod (volume : Measure ℝ)) ≤ (volume.restrict (Icc 0 H)).prod volume :=
    Measure.prod_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) le_rfl
  have hi := (F.a.band_mul_integrable hQ).mono_measure hm
  have hr : ∀ l t x, 0 ≤ R l t x := fun _ _ _ => div_nonneg (norm_nonneg _) (by norm_num)
  obtain ⟨hmr,hmd⟩ := ho.projection hg hp r
  have hmeas : Measurable (fun z : ℝ × ℝ => projectionTotal R D z.1 z.2) := by
    simp only [projectionTotal,projectionLoss_eq (hr _ _ _)]
    exact Finset.measurable_fun_sum _ fun l _ => ((hmd u l).sub (hmr u l)).max measurable_const
  apply hi.mono' hmeas.aestronglyMeasurable
  have ht : ∀ᵐ z ∂(dx H).prod (volume : Measure ℝ), z.1 ∈ Ioo 0 H :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [ht] with z hz
  have ht' := Ioo_subset_Icc_self hz
  have hn : 0 ≤ projectionTotal R D z.1 z.2 := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [Real.norm_of_nonneg hn]
  change projectionTotal R D z.1 z.2 ≤
    (∑ l, F.a.labelDensity z.1 z.2 l) * (C * f z.1)
  rw [Finset.sum_mul]
  by_cases hx : z.2 ∈ meshCell 0 N u.val
  · refine (projectionTotal_le (fun l => hr l z.1 z.2)).trans (Finset.sum_le_sum fun l _ => ?_)
    exact (hb z.2 hx z.1 hz l).trans_eq (by unfold f; ring)
  rw [show projectionTotal R D z.1 z.2 = 0 from projectionTotal_off_cell
    (γ := γ) (F := F) (r := r) (H₀ := H₀) (u := u) (t := z.1) hx]
  exact Finset.sum_nonneg fun l _ => mul_nonneg (F.a.density_pos ht' z.2 l)
    (mul_nonneg hC (bandCost_nonneg F.a hφ _ _ ht'))

theorem projection_integral (hg : 1 < γ) (hH : 0 ≤ H) (hp : IsCutProfile H₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {φ : ℝ → ℝ},
      F.Valid γ (reference γ) c b → F.Observables γ →
      (∀ t ∈ Icc 0 H, (∀ l, 0 ≤ F.v t (la l)) ∧ ∀ i, F.v t (ld i) ≤ 0) →
      IsLeafKernel φ → meshWidth 0 N ∈ Ioc (0:ℝ) (1/16) →
      (∀ l, F.a.φ l = leafShape φ (meshWidth 0 N ^ 5)) →
      SharedSpeed F.a H₀ (meshWidth 0 N) → ∀ r : Fin (10*N) ≃ ν, ProjectionIntegral γ F H₀ r := by
  obtain ⟨ε,C,hε,hC,hcut⟩ := cell_correction_bound hg hH hp
  refine ⟨ε,hε,?_⟩
  intro b hb c hc κ ν _ _ L N n F φ hv ho hvel hφ hw hf hs r
  have hb' := hcut b hb c hc hv hvel hφ hw hf hs
  have hi (u) := projection_cell_integrable hg hp ho hφ hC.le r u (hb' u)
  have : IsFiniteMeasure (dx H) := by unfold dx; infer_instance
  refine ⟨integrable_finsetSum _ (fun u _ => hi u),?_⟩
  rw [meshLoss]
  simp only [meshProjection]
  rw [integral_finsetSum _ (fun u _ => hi u)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_prod _ (hi u)]
  exact integral_congr_ae (Eventually.of_forall fun t =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => projectionTotal_off_cell
      (γ := γ) (F := F) (r := r) (H₀ := H₀) (u := u) (t := t) hx)).symm)

namespace ProjectionIntegral

theorem iterated (hi : ProjectionIntegral γ F H₀ r) :
    (∫ t in Ioo 0 H, ∫ x, meshProjection γ F H₀ r (t,x)) = meshLoss γ F H₀ r := by
  have : IsFiniteMeasure (dx H) := by unfold dx; infer_instance
  exact (integral_prod _ hi.integrable).symm.trans hi.eq

theorem line (hi : ProjectionIntegral γ F H₀ r) :
    IntegrableOn (meshProjection γ F H₀ r) (Ioo 0 H ×ˢ (univ : Set ℝ)) ∧
    (∫ z in Ioo 0 H ×ˢ (univ : Set ℝ), meshProjection γ F H₀ r z) = meshLoss γ F H₀ r := by
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
  exact ⟨hi.integrable,hi.eq⟩

theorem physical (hi : ProjectionIntegral γ F H₀ r) :
    IntegrableOn (meshProjection γ F H₀ r) (strip 1 H) ∧
    (∫ z in strip 1 H, meshProjection γ F H₀ r z) ≤ meshLoss γ F H₀ r := by
  have hsub : strip 1 H ⊆ Ioo 0 H ×ˢ (univ : Set ℝ) := fun _ hz => ⟨hz.1,mem_univ _⟩
  exact ⟨hi.line.1.mono_set hsub,(setIntegral_mono_set hi.line.1
    (Eventually.of_forall meshProjection_nonneg) hsub.eventuallySubset).trans_eq hi.line.2⟩

theorem residual_ae (hi : ProjectionIntegral γ F H₀ r) {R : ℝ × ℝ → GasMatrix}
    (hm : AEStronglyMeasurable R (volume.restrict (strip 1 H)))
    (hb : ∀ᵐ z ∂volume.restrict (strip 1 H), ‖R z‖ ≤ meshProjection γ F H₀ r z) :
    IntegrableOn R (strip 1 H) ∧ (∫ z in strip 1 H, ‖R z‖) ≤ meshLoss γ F H₀ r := by
  have hr := hi.physical.1.integrable.mono' hm hb
  exact ⟨hr,(integral_mono_ae hr.norm hi.physical.1 hb).trans hi.physical.2⟩

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

theorem residual (hi : ProjectionIntegral γ F H₀ r) {R : ℝ × ℝ → GasMatrix}
    (hm : Measurable R)
    (hb : ∀ᵐ z ∂volume.restrict (strip 1 H), ‖R z‖ ≤ meshProjection γ F H₀ r z) :
    IntegrableOn R (strip 1 H) ∧ (∫ z in strip 1 H, ‖R z‖) ≤ meshLoss γ F H₀ r :=
  hi.residual_ae hm.aestronglyMeasurable hb

theorem residual_iterated (hi : ProjectionIntegral γ F H₀ r) {R : ℝ × ℝ → GasMatrix}
    (hm : AEStronglyMeasurable R (volume.restrict (strip 1 H)))
    (hb : ∀ᵐ t ∂dx H, ∀ᵐ x ∂dx 1, ‖R (t,x)‖ ≤ meshProjection γ F H₀ r (t,x)) :
    IntegrableOn R (strip 1 H) ∧ (∫ z in strip 1 H, ‖R z‖) ≤ meshLoss γ F H₀ r := by
  have : IsFiniteMeasure (dx H) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx 1) := by unfold dx; infer_instance
  have he : volume.restrict (strip 1 H) = (dx H).prod (dx 1) := by
    rw [Measure.volume_eq_prod,strip,dx,dx,← Measure.prod_restrict]
  have hf := hi.physical.1.integrable
  rw [he] at hm hf
  have hle : ∀ᵐ z ∂(dx H).prod (dx 1), ‖R z‖ ≤ meshProjection γ F H₀ r z := by
    have hg := hf.aestronglyMeasurable
    have hme := hm.stronglyMeasurable_mk.measurable.norm
    have h : ∀ᵐ z ∂(dx H).prod (dx 1), ‖hm.mk R z‖ ≤ hg.mk _ z := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hme
        hg.stronglyMeasurable_mk.measurable)).mpr
      filter_upwards [hb,Measure.ae_ae_of_ae_prod hm.ae_eq_mk,
        Measure.ae_ae_of_ae_prod hg.ae_eq_mk] with t ht he hg'
      filter_upwards [ht,he,hg'] with x hx heq hgeq
      rwa [← heq,← hgeq]
    filter_upwards [h,hm.ae_eq_mk,hg.ae_eq_mk] with z hz heq hgeq
    rwa [heq,hgeq]
  rw [← he] at hm hle
  exact hi.residual_ae hm hle

end ProjectionIntegral
end Glass
