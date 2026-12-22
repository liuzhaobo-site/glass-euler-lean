import Paper.Sections.ForcedReconstruction

/-! Stability in L¹ of the normalized spatial reconstruction. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}


theorem reconstruction_stable {Z W R S : ℝ → GasMatrix} {A D : GasMatrix}
    (hz : ∀ x, HasDerivAt Z (Z x * R x) x)
    (hw : ∀ x, HasDerivAt W (W x * S x) x)
    (hr : Continuous R) (hs : Continuous S) (hi : Integrable R) (hj : Integrable S)
    (hδ : (∫ x, ‖R x‖) ≤ 1/2) (hb : ∀ x, ‖W x‖ ≤ B)
    (ha : (∫ y in Ioo (0:ℝ) 1, Z y) = A)
    (hd : (∫ y in Ioo (0:ℝ) 1, W y) = D) (x : ℝ) :
    ‖Z x - W x‖ ≤ 2 * (‖A - D‖ + B * ∫ y, ‖R y - S y‖) := by
  let F := fun x => W x * (R x - S x)
  have cz : Continuous Z := continuous_iff_continuousAt.mpr (fun t => (hz t).continuousAt)
  have cw : Continuous W := continuous_iff_continuousAt.mpr (fun t => (hw t).continuousAt)
  have cf : Continuous F := cw.mul (hr.sub hs)
  have hW (t) : ‖F t‖ ≤ B * ‖R t - S t‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _))
  have hu := (hi.sub hj).norm.const_mul B
  have hf : Integrable F := hu.mono' cf.aestronglyMeasurable (Eventually.of_forall hW)
  refine forced_reconstruction (Z := fun t => Z t - W t) ?_ hr hi hδ cf hf ?_ le_rfl ?_ x
  · intro t
    dsimp [F]
    rw [sub_mul,mul_sub,sub_add_sub_cancel]
    exact (hz t).sub (hw t)
  · rw [← integral_const_mul]
    exact integral_mono hf.norm hu hW
  · rw [integral_sub ((cz.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
      ((cw.integrableOn_Icc).mono_set Ioo_subset_Icc_self),ha,hd]

end Glass
