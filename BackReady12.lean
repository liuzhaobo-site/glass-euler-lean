import BackFamily12
import ChargeLaw12

/-! The actual reverse update on the full compact convex product.
All grids finer than a threshold, for fixed coarse count and principal
count, work with the same estimates. -/
noncomputable section
open Set Real Filter Glass.New12
namespace Glass.Reverse12.Weighted.RateMap

variable {γ H : ℝ} {H₀ φ : ℝ → ℝ}

theorem back_ready (hg : 1 < γ) (hH : 2048 ≤ H)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) : BackFamily γ H := by
  obtain ⟨ε,R₀,L,B,s,C,hε,hR₀,hL,hB,hs,hs',hC,make⟩ :=
    box_back hg hH hc hφ (2*targetCoeff+1)
  obtain ⟨η,hη,charge⟩ := charge_law hg hH hc φ
  refine ⟨min ε η,R₀,L,B,s,by positivity,hR₀,hL,hB,hs,hs',?_⟩
  intro n m b σ R hn hm hb hb' hσ hR
  filter_upwards [charge hb (hb'.trans (min_le_right _ _)) hσ.1 hC n m hm] with k h
  exact ⟨h.1,make hn hm h.1 h.2.1 h.2.2.1 hb (hb'.trans (min_le_left _ _)) hσ hR h.2.2.2⟩

theorem back_family (hg : 1 < γ) (hH : 2048 ≤ H) : BackFamily γ H := by
  obtain ⟨φ,hφ⟩ := exists_leaf_kernel
  exact back_ready hg hH smoothTransition_cut hφ

end Glass.Reverse12.Weighted.RateMap
