import Paper.Sections.MovedBudget

/-! §9.3. The three sources can use different choices of primitives. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]


theorem cut_on_unit {F : MeshRun (Fin L) κ ν N n H} {p : State}
    (hm : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (H₀ : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc 0 H) :
    IntegrableOn (fun x => ∑ l, cutLeafSource γ F.a F.U H₀ N t l x) (Ioo 0 1) := by
  let Z := fun x => stateMatrix γ (F.U t x)
  have hc : Continuous Z := continuous_iff_continuousAt.mpr fun x => (hm.spatial t ht x).continuousAt
  have hu (x) : IsUnit (Z x) := gasMatrix_isUnit _ _ _ _
  have hi : Continuous (fun x => (Z x)⁻¹) := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact continuous_iff_continuousAt.mpr fun x =>
      (differentiableAt_inverse (𝕜 := ℝ) (hu x)).continuousAt.comp (hc.continuousAt)
  apply integrable_finsetSum
  intro l _
  apply Integrable.sub
  · exact (((F.a.label_spec ht l).1.smul ((hc.mul continuous_const).mul hi)).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  exact (integrable_finsetSum _ fun u _ => cell_correction_integrable ht u l).integrableOn

theorem source_primitives {F : MeshRun (Fin L) κ ν N n H} {p : State} {H₀ : ℝ → ℝ}
    {S : Finset κ} {D E : ℝ → ℝ}
    (hm : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (hd : IntegrableOn D (Ioo 0 H)) (he : IntegrableOn E (Ioo 0 H))
    (hmv : ∀ᵐ t ∂volume.restrict (Icc 0 H),
      Integrable (moved γ F H₀ S t) ∧ PrimitiveBound (moved γ F H₀ S t) (D t))
    (hcut : ∀ t ∈ Icc 0 H, PrimitiveBound
      (fun z => ∑ l, cutLeafSource γ F.a F.U H₀ N t l z) (E t))
    (hr : IntegrableOn (Function.uncurry (rateError γ F H₀ S)) (strip 1 H)) :
    ∃ G : ℝ → ℝ, IntegrableOn G (Ioo 0 H) ∧
      (∫ t in Ioo 0 H, G t) = (∫ t in Ioo 0 H, D t) + (∫ t in Ioo 0 H, E t) +
        (∫ z in strip 1 H, ‖rateError γ F H₀ S z.1 z.2‖) ∧
      ∀ᵐ t ∂dx H, PrimitiveBound (runSource γ F H₀ S t) (G t) := by
  rw [IntegrableOn,Measure.volume_eq_prod,strip,← Measure.prod_restrict] at hr
  have hi := hr.norm.integral_prod_left
  refine ⟨_,(hd.add he).add hi,?_,?_⟩
  · rw [integral_add' (hd.add he) hi,integral_add' hd he,
      Measure.volume_eq_prod,strip,← Measure.prod_restrict]
    exact congrArg (_ + ·) (integral_prod _ hr.norm).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioo,hr.prod_right_ae,
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hmv] with t ht ht' hmv'
  have htc := Ioo_subset_Icc_self ht
  have hc := cut_on_unit (F := F) hm H₀ htc
  have hti : IntegrableOn (rateError γ F H₀ S t) (Ioo 0 1) := ht'
  have hp := hmv'.2.add (hcut t htc) hmv'.1.integrableOn hc
  exact (hp.add (PrimitiveBound.of_integrable hti) (hmv'.1.integrableOn.add hc) hti).congr
    (ae_of_all _ fun x => (source_split F H₀ S t x).symm)

end Glass
