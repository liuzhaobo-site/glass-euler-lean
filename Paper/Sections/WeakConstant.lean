import Paper.Sections.SpatialTest
import Paper.Sections.Moment
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! On the material interval a function with vanishing distributional
derivative is almost everywhere constant. -/

open MeasureTheory Set Filter Function
open scoped ContDiff
namespace Glass

/-- A smooth function of zero integral, supported inside the interval,
has a smooth primitive still supported strictly inside the interval. -/
private theorem primitive_zero {L : ℝ} {g : ℝ → ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hne : K.Nonempty) (hs : K ⊆ Ioo 0 L)
    (hg : ContDiff ℝ ∞ g) (hzero : ∀ x ∉ K, g x = 0) (hi : (∫ x, g x ∂dx L) = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo 0 L ∧
      deriv ψ = g := by
  obtain ⟨a, ha, hmin⟩ := hK.exists_isLeast hne
  obtain ⟨b, hb, hmax⟩ := hK.exists_isGreatest hne
  let ψ (x : ℝ) := ∫ y in (0 : ℝ)..x, g y
  have hd (x : ℝ) : HasDerivAt ψ (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable 0 x)
      hg.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  have he : deriv ψ = g := funext fun x => (hd x).deriv
  have hc : ContDiff ℝ ∞ ψ :=
    contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, he.symm ▸ hg⟩
  have hsub : support ψ ⊆ Icc a b := by
    intro x hx
    change ψ x ≠ 0 at hx
    constructor
    · by_contra! h
      have hE : EqOn g (fun _ => 0) (uIcc 0 x) := by
        intro y hy
        exact hzero y fun hyK => (not_le_of_gt
          (hy.2.trans_lt (max_lt (hs ha).1 h))) (hmin hyK)
      apply hx
      unfold ψ
      rw [intervalIntegral.integral_congr hE]
      simp
    · by_contra! h
      apply hx
      have hfull : (∫ y, g y) = 0 := by
        rw [dx, setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun y hy => hzero y (mt (@hs y) hy))] at hi
        exact hi
      unfold ψ
      rw [intervalIntegral.integral_of_le ((hs hb).1.trans h).le]
      refine Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero ?_) hfull
      exact fun y hy => hzero y fun hyK => hy ⟨(hs hyK).1, (hmax hyK).trans h.le⟩
  exact ⟨ψ, hc, HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub,
    (closure_minimal hsub isClosed_Icc).trans (Icc_subset_Ioo (hs ha).1 (hs hb).2), he⟩

theorem weak_constant {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hf : Integrable f (dx L))
    (hd : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 L →
      (∫ x, f x * deriv ψ x ∂dx L) = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂dx L, f x = c := by
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  obtain ⟨χ, hχ, hχc, hχs, _, hpos⟩ := exists_spatial_test hL
  let c := (∫ x, f x * χ x ∂dx L) / (∫ x, χ x ∂dx L)
  have hi {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
      Integrable (fun x => f x * g x) (dx L) := by
    obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hg.continuous
    exact hf.mul_bdd hg.continuous.aestronglyMeasurable (Eventually.of_forall hM)
  have htest (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
      (hs : tsupport g ⊆ Ioo 0 L) : (∫ x, (f x - c) * g x ∂dx L) = 0 := by
    let k := (∫ x, g x ∂dx L) / (∫ x, χ x ∂dx L)
    let G := fun x => g x - k * χ x
    let K := insert (L/2) (tsupport g ∪ tsupport χ)
    have hK : IsCompact K := (IsCompact.union hc hχc).insert _
    have hS : K ⊆ Ioo 0 L :=
      insert_subset ⟨half_pos hL, half_lt_self hL⟩ (union_subset hs hχs)
    have hzero : ∀ x ∉ K, G x = 0 := by
      intro x hx
      have h₁ : x ∉ tsupport g := fun h => hx (Or.inr (Or.inl h))
      have h₂ : x ∉ tsupport χ := fun h => hx (Or.inr (Or.inr h))
      simp [G, image_eq_zero_of_notMem_tsupport h₁, image_eq_zero_of_notMem_tsupport h₂]
    have hgi : Integrable g (dx L) := hg.continuous.integrable_of_hasCompactSupport hc
    have hχi : Integrable χ (dx L) := hχ.continuous.integrable_of_hasCompactSupport hχc
    have hGi : (∫ x, G x ∂dx L) = 0 := by
      unfold G
      rw [integral_sub hgi (hχi.const_mul k), integral_const_mul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hpos.ne').symm
    obtain ⟨ψ, hψ, hψc, hψs, he⟩ := primitive_zero hK (insert_nonempty _ _) hS
      (hg.sub (contDiff_const.mul hχ)) hzero hGi
    have hz := hd ψ hψ hψc hψs
    rw [he] at hz
    simp only [mul_sub, mul_left_comm (f _) k] at hz
    rw [integral_sub (hi hg hc) ((hi hχ hχc).const_mul k), integral_const_mul] at hz
    simp_rw [sub_mul]
    rw [integral_sub (hi hg hc) (hgi.const_mul c), integral_const_mul, sub_eq_zero,
      sub_eq_zero.mp hz]
    unfold c k
    ring
  have hfc : Integrable (fun x => f x - c) (dx L) := hf.sub (integrable_const _)
  have hp := spatial_test hfc fun g hg hc hs _ => (htest g hg hc hs).ge
  have hn := spatial_test hfc.neg (by
    intro g hg hc hs _
    simpa only [Pi.neg_apply, neg_mul, integral_neg, htest g hg hc hs, neg_zero] using
      (le_refl (0 : ℝ)))
  refine ⟨c, ?_⟩
  filter_upwards [hp, hn] with x hx hy
  exact sub_eq_zero.mp (le_antisymm (neg_nonneg.mp hy) hx)

end Glass
