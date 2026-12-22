import Paper.Sections.CompatIncrement
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! §7.3. One exceptional set of times for the compatibility identity
on the entire real line. Each compact window uses its own product bound. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Matrix.Norms.Operator NNReal Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {Z R Φ : ℝ → ℝ → GasMatrix} {H : ℝ} {J K : ℝ≥0}

private theorem mixed_window (hh : 0 ≤ H)
    (hz : ∀ s ∈ Icc 0 H, ∀ x, HasDerivAt (Z s) (Z s x * R s x) x)
    (hr : ∀ s ∈ Icc 0 H, Continuous (R s))
    (hl : ∀ x, LipschitzOnWith J (fun s => Z s x) (Icc 0 H))
    (hk : ∀ x, LipschitzOnWith K (fun s => R s x) (Icc 0 H)) (a : ℝ) :
    ∀ᵐ t ∂dx H, (∀ x, DifferentiableAt ℝ (fun s => R s x) t) →
      Continuous (matrixTime R t) → ∀ x, x-a ∈ Ioo (0:ℝ) 1 →
      DifferentiableAt ℝ (fun s => Z s x) t ∧ HasDerivAt (matrixTime Z t)
        (matrixTime Z t x * R t x + Z t x * matrixTime R t x) x := by
  let A := fun t x => Z t (x+a)
  let B := fun t x => R t (x+a)
  have ha (s : ℝ) (hs : s ∈ Icc 0 H) (x : ℝ) :
      HasDerivAt (A s) (A s x * B s x) x :=
    (hz s hs (x+a)).comp_add_const x a
  have hA (s : ℝ) (hs : s ∈ Icc 0 H) : Continuous (A s) :=
    continuous_iff_continuousAt.mpr fun x => (ha s hs x).continuousAt
  have hB (s : ℝ) (hs : s ∈ Icc 0 H) : Continuous (B s) :=
    (hr s hs).comp (continuous_id.add continuous_const)
  obtain ⟨L,hL⟩ := product_lip hA hB (fun x => hl (x+a)) (fun x => hk (x+a))
  have hi := interval_time (W := spatialProduct A B) hh
    (fun s hs => (hA s hs).mul (hB s hs)) hL
  have h₀ : AbsolutelyContinuousOnInterval (fun s => A s 0) 0 H := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := J)
    rw [uIcc_of_le hh]
    exact hl (0+a)
  unfold dx at hi ⊢
  filter_upwards [hi,ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae h₀.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht h hd
  rw [uIcc_of_le hh] at hd
  intro hdt hct x hx
  have htB : Continuous (matrixTime B t) := hct.comp (continuous_id.add continuous_const)
  have hm := differentiated_spatial h ha hB (fun y => hdt (y+a)) htB
    (hd (Ioo_subset_Icc_self h)) ht.1 ht.2 _ hx
  have hv := ((hd (Ioo_subset_Icc_self h)).hasDerivAt.add (ht.2 _ hx)).differentiableAt
  refine ⟨hv.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [Icc_mem_nhds h.1 h.2] with s hs
    have hprod : Continuous (spatialProduct A B s) := (hA s hs).mul (hB s hs)
    change Z s x = A s 0 + ∫ y in (0:ℝ)..(x-a), A s y * B s y
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => ha s hs y)
      (hprod.intervalIntegrable 0 (x-a)),add_sub_cancel]
    simp only [A,sub_add_cancel]
  have h' := hm.comp_sub_const x a
  simp only [A,B,matrixTime,sub_add_cancel] at h'
  exact h'

theorem compat_line (hh : 0 ≤ H)
    (hz : ∀ s ∈ Icc 0 H, ∀ x, HasDerivAt (Z s) (Z s x * R s x) x)
    (hu : ∀ s ∈ Icc 0 H, ∀ x, IsUnit (Z s x))
    (hr : ∀ s ∈ Icc 0 H, Continuous (R s))
    (hl : ∀ x, LipschitzOnWith J (fun s => Z s x) (Icc 0 H))
    (hk : ∀ x, LipschitzOnWith K (fun s => R s x) (Icc 0 H)) :
    ∀ᵐ t ∂dx H, (∀ x, DifferentiableAt ℝ (fun s => R s x) t) →
      Continuous (matrixTime R t) → Differentiable ℝ (Φ t) →
      ∀ x, DifferentiableAt ℝ (fun s => Z s x) t ∧
        HasDerivAt (compatError Z Φ t) (compatSource Z R Φ t x) x := by
  have h := ae_all_iff.mpr fun k : ℤ => mixed_window hh hz hr hl hk ((k:ℝ)/2)
  unfold dx at h ⊢
  filter_upwards [h,ae_restrict_mem measurableSet_Ioo] with t ht hmem
  intro hd hc hΦ x
  have hw : x-((⌊2*x-1/2⌋:ℤ):ℝ)/2 ∈ Ioo (0:ℝ) 1 := by
    constructor <;> linarith only [Int.floor_le (2*x-1/2),Int.lt_floor_add_one (2*x-1/2)]
  obtain ⟨htx,hm⟩ := ht _ hd hc _ hw
  refine ⟨htx,?_⟩
  have h' := Ioo_subset_Icc_self hmem
  unfold compatSource gasBracket
  rw [← add_sub_assoc]
  exact compat_local (hu t h' x) (hz t h' x) hm (hΦ x)

end Glass

