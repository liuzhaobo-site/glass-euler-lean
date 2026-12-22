import Paper.Sections.DifferentiatedSpatial
import Paper.Sections.ProductLip
import Paper.Sections.IntervalTime

/-! §7.3. Time slices on which the compatibility identity integrates
between every two interior points. No second time derivative occurs. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

open scoped NNReal

variable {Z R Φ : ℝ → ℝ → GasMatrix} {H t : ℝ} {J K : ℝ≥0}

def compatSource (Z R Φ : ℝ → ℝ → GasMatrix) (s x : ℝ) :=
  Z s x * (matrixTime R s x + matrixSpace Φ s x + gasBracket (R s x) (Φ s x)) * (Z s x)⁻¹

theorem compat_increment (hh : 0 ≤ H)
    (hz : ∀ s ∈ Icc 0 H, ∀ x, HasDerivAt (Z s) (Z s x * R s x) x)
    (hu : ∀ s ∈ Icc 0 H, ∀ x, IsUnit (Z s x))
    (hr : ∀ s ∈ Icc 0 H, Continuous (R s))
    (hl : ∀ x, LipschitzOnWith J (fun s => Z s x) (Icc 0 H))
    (hk : ∀ x, LipschitzOnWith K (fun s => R s x) (Icc 0 H)) :
    ∀ᵐ t ∂dx H, (∀ x, DifferentiableAt ℝ (fun s => R s x) t) →
      Continuous (matrixTime R t) → Differentiable ℝ (Φ t) → Continuous (matrixSpace Φ t) →
      ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1,
        compatError Z Φ t x - compatError Z Φ t y = ∫ z in y..x, compatSource Z R Φ t z := by
  have hZ (s : ℝ) (hs : s ∈ Icc 0 H) : Continuous (Z s) :=
    continuous_iff_continuousAt.mpr fun x => (hz s hs x).continuousAt
  obtain ⟨L,hL⟩ := product_lip hZ hr hl hk
  have hi := interval_time (W := spatialProduct Z R) hh
    (fun s hs => (hZ s hs).mul (hr s hs)) hL
  have h₀ : AbsolutelyContinuousOnInterval (fun s => Z s 0) 0 H := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := J)
    rw [uIcc_of_le hh]
    exact hl 0
  unfold dx at hi ⊢
  filter_upwards [hi,ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae h₀.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t hh' ht hd
  rw [uIcc_of_le hh] at hd
  intro hdt hct hΦ hΦ' x hx y hy
  have h := Ioo_subset_Icc_self ht
  have hm := differentiated_spatial ht hz hr hdt hct (hd h) hh'.1 hh'.2
  have hzi : Continuous (fun x => (Z t x)⁻¹) := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact continuous_iff_continuousAt.mpr fun x =>
      (differentiableAt_inverse (𝕜 := ℝ) (hu t h x)).continuousAt.comp (hZ t h).continuousAt
  have hΦc := hΦ.continuous
  have hc : Continuous (compatSource Z R Φ t) :=
    ((hZ t h).mul ((hct.add hΦ').add (((hr t h).mul hΦc).sub
      (hΦc.mul (hr t h))))).mul hzi
  have sub : uIcc y x ⊆ Ioo (0:ℝ) 1 := by
    rcases le_total y x with he|he
    · rw [uIcc_of_le he]
      exact Icc_subset_Ioo hy.1 hx.2
    · rw [uIcc_comm,uIcc_of_le he]
      exact Icc_subset_Ioo hx.1 hy.2
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hzz => ?_)
    (hc.intervalIntegrable y x)
  unfold compatSource gasBracket
  rw [← add_sub_assoc]
  exact compat_local (hu t h z) (hz t h z) (hm z (sub hzz)) (hΦ z)

end Glass
