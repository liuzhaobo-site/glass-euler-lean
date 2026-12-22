import Next.RightWindow
import Next.Train

open Set MeasureTheory
namespace Glass

variable {γ b : ℝ} {n : ℕ} {w z : Fin n → ℝ} {f : Profile} {U : Path}

theorem train_trace (hg : 1 < γ)
    (hi : SliceEq 2 (U 0) (fun x => train γ b w z f (x-1))) :
    SliceEq 1 (fun y => U 0 (y+1)) f := by
  have ht := right_window_ae (P := fun x => U 0 x = train γ b w z f (x-1)) hi
  unfold SliceEq
  filter_upwards [ht,ae_restrict_mem measurableSet_Ioo] with y hy hm
  rw [hy, add_sub_cancel_right]
  exact (train_spec (b := b) hg w z f).1 y hm

/-- Restrict the actual increment representative, keeping its pointwise
amplitude and variation under the same joint budget. -/
theorem right_gain (hg : 1 < γ)
    (hi : SliceEq 2 (U 0) (fun x => train γ b w z f (x-1))) {t D : ℝ}
    (h : ∃ g : ℝ → ℝ, (fun y => entropy γ (U t y) - entropy γ (U 0 y)) =ᵐ[dx 2] g ∧
      (⨆ y ∈ Ioo (0:ℝ) 2, ENNReal.ofReal |g y|) + eVariationOn g (Ioo 0 2) ≤
        ENNReal.ofReal D) :
    ∃ g : ℝ → ℝ, (fun y => entropy γ (U t (y+1)) - entropy γ (f y)) =ᵐ[dx 1] g ∧
      (⨆ y ∈ Ioo (0:ℝ) 1, ENNReal.ofReal |g y|) + eVariationOn g (Ioo 0 1) ≤
        ENNReal.ofReal D := by
  obtain ⟨g,he,hb⟩ := h
  have hm : MapsTo (fun y : ℝ => y+1) (Ioo 0 1) (Ioo 0 2) := by
    intro y hy
    exact ⟨add_pos hy.1 zero_lt_one, by linarith only [hy.2]⟩
  have hv := eVariationOn.comp_le_of_monotoneOn g (fun y => y+1)
    (fun _ _ _ _ h => add_le_add_left h _) hm
  refine ⟨fun y => g (y+1), ?_, (add_le_add ?_ hv).trans hb⟩
  · have ht := train_trace hg hi
    unfold SliceEq at ht
    have ha := right_window_ae (P := fun y => entropy γ (U t y) - entropy γ (U 0 y) = g y) he
    filter_upwards [ht,ha] with y hy ha'
    simpa only [hy] using ha'
  · exact iSup_le fun y => iSup_le fun hy => le_iSup₂_of_le (y+1) (hm hy) le_rfl

end Glass
