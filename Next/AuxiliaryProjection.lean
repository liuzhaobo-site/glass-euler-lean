import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! §4.1. Nonphysical fronts project signed entropy jumps onto spatial
intervals. Stopping an edge may shorten its projection. -/
open Set MeasureTheory
namespace Glass

variable {ι : Type*} [Fintype ι]

noncomputable def auxiliaryGain (e x y : ι → ℝ) (z : ℝ) :=
  ∑ i, (Ioc (x i) (y i)).indicator (fun _ => e i) z

private theorem auxiliary_mass (e x y : ι → ℝ) (hxy : ∀ i, x i ≤ y i) :
    Integrable (auxiliaryGain e x y) ∧
    (∫ z, auxiliaryGain e x y z) = ∑ i, e i * (y i-x i) := by
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      Integrable ((Ioc (x i) (y i)).indicator (fun _ => e i)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold auxiliaryGain
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ measurableSet_Ioc,Real.volume_real_Ioc_of_le (hxy i),
    smul_eq_mul,mul_comm]

/-- The active absolute strengths on each time slice give a bound on
the sum of the individual strengths weighted by their lifetimes. -/
theorem auxiliary_duration (e t₀ t₁ : ι → ℝ) {T B : ℝ} (hT : 0 ≤ T)
    (ht : ∀ i, 0 ≤ t₀ i ∧ t₀ i ≤ t₁ i ∧ t₁ i ≤ T)
    (hb : ∀ᵐ t ∂volume.restrict (Icc 0 T), auxiliaryGain (fun i => |e i|) t₀ t₁ t ≤ B) :
    (∑ i, |e i| * (t₁ i-t₀ i)) ≤ T * B := by
  obtain ⟨hi,he⟩ := auxiliary_mass (fun i => |e i|) t₀ t₁ (fun i => (ht i).2.1)
  have hs (t : ℝ) (hn : t ∉ Icc 0 T) : auxiliaryGain (fun i => |e i|) t₀ t₁ t = 0 := by
    refine Finset.sum_eq_zero fun i _ => indicator_of_notMem ?_ _
    exact fun h => hn ⟨(ht i).1.trans h.1.le,h.2.trans (ht i).2.2⟩
  rw [← he,← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  refine (integral_mono_ae hi.integrableOn (integrable_const B) hb).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Icc_of_le hT,sub_zero,smul_eq_mul]

/-- A speed cap controls even a clipped projection. Neither endpoint
needs to lie in the spatial observation interval. -/
theorem auxiliary_projection (e x y t₀ t₁ : ι → ℝ) {S M : ℝ} (hS : 0 ≤ S)
    (hxy : ∀ i, x i ≤ y i) (hspan : ∀ i, y i-x i ≤ S*(t₁ i-t₀ i))
    (hM : (∑ i, |e i| * (t₁ i-t₀ i)) ≤ M) :
    IntegrableOn (auxiliaryGain e x y) (Ioo 0 1) ∧
    (∫ z in Ioo (0:ℝ) 1, |auxiliaryGain e x y z|) ≤ S*M := by
  have hi := (auxiliary_mass e x y hxy).1
  obtain ⟨hj,he⟩ := auxiliary_mass (fun i => |e i|) x y hxy
  have hbound (z : ℝ) : |auxiliaryGain e x y z| ≤ auxiliaryGain (fun i => |e i|) x y z := by
    unfold auxiliaryGain
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : z ∈ Ioc (x i) (y i) <;> simp [h]
  refine ⟨hi.integrableOn,?_⟩
  refine (setIntegral_le_integral hi.abs (ae_of_all _ fun _ => abs_nonneg _)).trans ?_
  refine (integral_mono hi.abs hj hbound).trans ?_
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hM hS)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm S]
  exact mul_le_mul_of_nonneg_left (hspan i) (abs_nonneg _)

end Glass
