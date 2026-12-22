import Paper.Sections.TraceMesh
import Paper.Sections.ReverseTarget

/-! §6.1. The terminal entropy in (6.2) contributes at most its
whole-line variation to the matching residual, uniformly in the mesh. -/

open Set
namespace Glass

variable {n j : ℕ}

theorem star_variation (hn : 0 < n) {S : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hs : eVariationOn S univ ≤ ENNReal.ofReal B) :
    ‖adjacent (midSamples n S)‖ ≤ B := by
  rw [PiLp.norm_eq_of_L1]
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  refine (variation_means hn S).trans ?_
  exact iInf_le_of_le ⟨S,Filter.EventuallyEq.rfl⟩
    ((eVariationOn.mono S (subset_univ (Ioo 0 1))).trans hs)

theorem star_residual {S : ℝ → ℝ} {B : ℝ} {pulses : Fin j → Strengths n}
    {out : CellMeans n} {R : ℝ} (hr : ‖adjacent out - ∑ i, pulses i‖ ≤ R)
    (hstar : ‖adjacent (midSamples n S)‖ ≤ B) :
    ‖(adjacent out - adjacent (midSamples n S)) - ∑ i, pulses i‖ ≤ R + B := by
  rw [sub_right_comm]
  exact (norm_sub_le _ _).trans (add_le_add hr hstar)

end Glass
