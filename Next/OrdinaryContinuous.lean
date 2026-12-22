import Next.OrdinaryChange

/-! §§7.2, 8.4. For a fixed integrable density, continuity of the
ordinary column requires only a local bound on the generator. -/
open MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem ordinaryColumn_continuous {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {A : X → ℝ → GasMatrix} {f : ℝ → ℝ} {R : X → GasMatrix} {M : ℝ}
    (hA : Continuous (Function.uncurry A)) (hu : ∀ x z, IsUnit (A x z))
    (hz : ∀ x z, ‖A x z‖ ≤ M) (hi : ∀ x z, ‖(A x z)⁻¹‖ ≤ M)
    (hf : Integrable f) (hR : Continuous R) :
    Continuous (fun x => ordinaryColumn (A x) f (R x)) := by
  have hF (x : X) : Continuous (A x) :=
    hA.comp ((continuous_const (y := x)).prodMk continuous_id)
  have hG (z : ℝ) : Continuous (fun x => A x z) :=
    hA.comp (continuous_id.prodMk (continuous_const (y := z)))
  have hI (z : ℝ) : Continuous (fun x => (A x z)⁻¹) := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact continuous_iff_continuousAt.mpr fun x =>
      ContinuousAt.comp (f := fun u => A u z) (x := x)
        (differentiableAt_inverse (𝕜 := ℝ) (hu x z)).continuousAt (hG z).continuousAt
  apply continuous_iff_continuousAt.mpr
  intro x₀
  let B := ‖R x₀‖ + 1
  have hM := (norm_nonneg _).trans (hz x₀ 0)
  have hB : ∀ᶠ x in 𝓝 x₀, ‖R x‖ < B :=
    (hR.norm.tendsto x₀).eventually (gt_mem_nhds (lt_add_one _))
  unfold ordinaryColumn
  refine continuousAt_of_dominated
    (F := fun x z => A x z * (f z • R x) * (A x z)⁻¹) ?_ ?_
    (((hf.norm.mul_const B).const_mul M).mul_const M) ?_
  · exact Eventually.of_forall fun x =>
      (conjugate_variation (hF x) (hu x) (hz x) (hi x)
        (hf.smul_const (R x)) le_rfl).1.aestronglyMeasurable
  · filter_upwards [hB] with x hx
    exact ae_of_all _ fun z => by
      have hs : ‖f z • R x‖ ≤ ‖f z‖ * B := by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left hx.le (norm_nonneg _)
      exact (norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul (hz x z) hs (norm_nonneg _) hM))
        (hi x z) (norm_nonneg _) (mul_nonneg hM ((norm_nonneg _).trans hs)))
  · exact ae_of_all _ fun z =>
      (((hG z).mul ((continuous_const (y := f z)).smul hR)).mul (hI z)).continuousAt

end Glass
