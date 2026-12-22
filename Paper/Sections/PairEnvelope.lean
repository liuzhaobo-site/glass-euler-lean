import Paper.Sections.Blend
import Paper.Sections.GeneratorBound
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! §8. A summable envelope over all ordered label pairs.
No counting of the number of split events is needed. -/
open Set MeasureTheory Filter
open scoped Matrix.Norms.Operator
namespace Glass
variable {ι : Type*} [Fintype ι] {M K V H : ℝ} {B : ι → ℝ}
    {w : ι → ι → ℝ → ℝ} {G : ℝ → ℝ}

theorem pair_envelope (hB : ∀ i, 0 ≤ B i) (ht : ∑ i, B i ≤ 2*V)
    (hw : ∀ i j, Integrable (w i j)) (hi : ∀ i j, (∫ s, w i j s) ≤ M)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hn : ∀ i j s, 0 ≤ w i j s)
    (hm : AEStronglyMeasurable G (volume.restrict (Ioo 0 H)))
    (hg : ∀ s ∈ Ioo 0 H, 0 ≤ G s ∧
      G s ≤ K*(2*V)*(∑ i, ∑ j, B i * B j * w i j s)) :
    IntegrableOn G (Ioo 0 H) ∧ (∫ s in Ioo 0 H, G s) ≤ 8*K*M*V^3 := by
  have hx : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => hB i
  have hv : 0 ≤ V := by linarith
  let F := fun s => ∑ i, ∑ j, B i * B j * w i j s
  have row (i : ι) : Integrable (fun s => ∑ j, B i * B j * w i j s) :=
    integrable_finsetSum _ (fun j _ => (hw i j).const_mul _)
  have hF : Integrable F := integrable_finsetSum _ (fun i _ => row i)
  have hpos (s) : 0 ≤ F s := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hB i) (hB j)) (hn i j s)
  have hnorm : ∀ᵐ s ∂volume.restrict (Ioo 0 H), ‖G s‖ ≤ K*(2*V)*F s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (hg s hs).1]
    exact (hg s hs).2
  have hI := (hF.integrableOn.const_mul (K*(2*V))).mono' hm hnorm
  refine ⟨hI,?_⟩
  have hs : (∫ s, F s) ≤ (2*V)^2*M := by
    unfold F
    rw [integral_finsetSum _ (fun i _ => row i)]
    calc
      _ ≤ ∑ i, ∑ j, B i * B j * M := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [integral_finsetSum _ (fun j _ => (hw i j).const_mul _)]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hi i j) (mul_nonneg (hB i) (hB j))
      _ = (∑ i, B i)^2*M := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum,sq,← Finset.sum_mul]
      _ ≤ _ := by gcongr
  calc
    _ ≤ ∫ s in Ioo 0 H, K*(2*V)*F s :=
      integral_mono_ae hI (hF.integrableOn.const_mul _)
        (hnorm.mono fun _ h => (le_abs_self _).trans h)
    _ ≤ K*(2*V)*((2*V)^2*M) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral hF
        (Eventually.of_forall hpos)).trans hs) (by positivity)
    _ = _ := by ring
end Glass
