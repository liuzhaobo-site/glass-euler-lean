import Paper.Sections.EntropyPair
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Glass

theorem entropy_measurable (γ : ℝ) : Measurable (entropy γ) := by
  have hc (i : Fin 3) : Measurable (fun u : State => u i) :=
    (EuclideanSpace.proj i : State →L[ℝ] ℝ).continuous.measurable
  change Measurable (fun u : State => Real.log
    ((γ-1) / u 0 * (u 2 - u 1 ^ 2 / 2) * u 0 ^ γ))
  exact (((measurable_const.div (hc 0)).mul
    ((hc 2).sub (((hc 1).pow_const 2).div_const 2))).mul
      ((hc 0).pow_const γ)).log

theorem moment_continuous {γ L T : ℝ} {U : Path} (hg : 1 < γ)
    (hu : Admissible γ L T U) (hc : TimeContinuous L T U)
    {ψ : ℝ → ℝ} (hp : Continuous ψ) (hpc : HasCompactSupport ψ) :
    ContinuousOn (fun t => ∫ x, entropy γ (U t x) * ψ x ∂dx L) (Icc 0 T) := by
  obtain ⟨K,hK,hphys,hr⟩ := hu.2.1
  have hd : ContDiffOn ℝ 1 (entropy γ) {u | Physical γ u} :=
    (entropy_smooth hg).of_le (by decide)
  obtain ⟨C,hC⟩ := (((hd.locallyLipschitzOn (physical_convex hg)).mono
    hphys).exists_lipschitzOnWith_of_compact hK)
  obtain ⟨B,hB⟩ := hpc.exists_bound_of_continuous hp
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hd.continuousOn.mono hphys)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have : IsFiniteMeasure (dx L) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hi (t : ℝ) (ht : t ∈ Icc 0 T) :
      Integrable (fun x => entropy γ (U t x) * ψ x) (dx L) := by
    have hm := (entropy_measurable γ).comp_aemeasurable (hc t ht).1.aemeasurable
    refine (integrable_const (M * B)).mono' (hm.mul hp.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hr t ht] with x hx
    rw [norm_mul]
    exact mul_le_mul (hM _ hx) (hB x) (norm_nonneg _) ((norm_nonneg _).trans (hM _ hx))
  intro s hs
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun t => (C : ℝ) * B * l1 L (U t) (U s))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← integral_sub (hi t ht) (hi s hs), l1, ← integral_const_mul]
    apply (norm_integral_le_integral_norm _).trans
    refine integral_mono_ae ((hi t ht).sub (hi s hs)).norm
      ((((hc t ht).1.sub (hc s hs).1).norm).const_mul _) ?_
    filter_upwards [hr t ht, hr s hs] with x hx hy
    change ‖entropy γ (U t x) * ψ x - entropy γ (U s x) * ψ x‖ ≤ _
    rw [← sub_mul, norm_mul, mul_right_comm (C : ℝ)]
    exact mul_le_mul (hC.norm_sub_le hx hy) (hB x) (norm_nonneg _) (by positivity)
  · simpa only [mul_zero] using (hc s hs).2.const_mul ((C : ℝ) * B)

theorem exists_spatial_test {L : ℝ} (hL : 0 < L) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo 0 L ∧
      (∀ x, 0 ≤ ψ x) ∧ 0 < ∫ x, ψ x ∂dx L := by
  obtain ⟨ψ,hs,hc,hd,hr,he⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (Ioo_mem_nhds (half_pos hL) (half_lt_self hL))
  have hn : 0 ≤ ψ := fun x => (hr (mem_range_self x)).1
  refine ⟨ψ,hd,hc,hs,hn,?_⟩
  unfold dx
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
    image_eq_zero_of_notMem_tsupport (mt (@hs x) hx))]
  exact hd.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc hn (he ▸ one_ne_zero)

end Glass
