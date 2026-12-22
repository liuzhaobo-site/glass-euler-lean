import Paper.Sections.Simple
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! §6.2. The variation of velocity on a spatial slice is controlled by
the pressure increment. No differentiability at the two ends is required. -/

open Set
namespace Glass

theorem pressure_variation {a b : ℝ} {P v : ℝ → ℝ} (hab : a ≤ b)
    (hP : ContinuousOn P (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hP' : DifferentiableOn ℝ P (Ioo a b)) (hv' : DifferentiableOn ℝ v (Ioo a b))
    (hd : ∀ x ∈ Ioo a b, |deriv v x| ≤ deriv P x) :
    MonotoneOn P (Icc a b) ∧
      eVariationOn v (Icc a b) ≤ ENNReal.ofReal (P b - P a) ∧
      eVariationOn P (Icc a b) ≤ ENNReal.ofReal (P b - P a) := by
  have hp : MonotoneOn P (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hP
    · rwa [interior_Icc]
    · rw [interior_Icc]
      exact fun x hx => (abs_nonneg _).trans (hd x hx)
  have hplus : MonotoneOn (P + v) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (hP.add hv)
    · rw [interior_Icc]
      exact hP'.add hv'
    rw [interior_Icc]
    intro x hx
    have hm := isOpen_Ioo.mem_nhds hx
    rw [deriv_add (hP'.differentiableAt hm) (hv'.differentiableAt hm)]
    linarith only [(abs_le.mp (hd x hx)).1]
  have hminus : MonotoneOn (P - v) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (hP.sub hv)
    · rw [interior_Icc]
      exact hP'.sub hv'
    rw [interior_Icc]
    intro x hx
    have hm := isOpen_Ioo.mem_nhds hx
    rw [deriv_sub (hP'.differentiableAt hm) (hv'.differentiableAt hm)]
    exact sub_nonneg.mpr (abs_le.mp (hd x hx)).2
  have he := hp.eVariationOn_eq (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [inter_self] at he
  refine ⟨hp,le_trans ?_ he.le,he.le⟩
  apply iSup_le
  rintro ⟨n,⟨u,hu,hs⟩⟩
  refine le_trans ?_ (eVariationOn.sum_le (n := n) (f := P) hu hs)
  refine Finset.sum_le_sum fun i _ => ?_
  have hm := hu (Nat.le_succ i)
  have h₁ := hplus (hs i) (hs (i+1)) hm
  have h₂ := hminus (hs i) (hs (i+1)) hm
  simp only [Pi.add_apply,Pi.sub_apply] at h₁ h₂
  rw [edist_dist,edist_dist,Real.dist_eq,Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (hp (hs i) (hs (i+1)) hm))]
  exact ENNReal.ofReal_le_ofReal (abs_le.mpr
    ⟨by linarith only [h₁],by linarith only [h₂]⟩)

end Glass
