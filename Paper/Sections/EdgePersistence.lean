import Paper.Sections.EdgeEvolution
import Paper.Sections.GapFirst

/-! Persistence of a positive initial gap. The instantaneous equations
are needed only up to a hypothetical first contact. -/
open Set MeasureTheory
open scoped NNReal
namespace Glass
variable {ι κ : Type} [Fintype ι] [Fintype κ] {i j j₂ : SpeedBand}
    {H V γ σ : ℝ} {L N : ℝ≥0} {Y W : ℝ → ℝ}

theorem edge_persistence (F : TrialBand ι j H) (G : TrialBand κ j₂ H)
    (hg : 1 < γ) (hσ : σ = 1 ∨ σ = -1)
    (hij : i ≠ j) (hik : i ≠ j₂) (hH : 0 ≤ H) (hv : V ≤ 1/24)
    (hf : F.total H ≤ 2*V) (hg' : G.total H ≤ 2*V)
    (hy : LipschitzOnWith L Y (Icc 0 H)) (hw : LipschitzOnWith N W (Icc 0 H))
    (hs : InSpeedBand H i Y) (h₀ : Y 0 < W 0)
    (he : ∀ᵐ t ∂volume.restrict (Icc 0 H), Y t ≤ W t →
      ∃ v w : ℝ, HasDerivAt Y v t ∧ HasDerivAt W w t ∧ |v| ≤ 3/2 ∧ |w| ≤ 3/2 ∧
        EdgeEvolution γ σ V (Y t) (W t) v w (fun x =>
          bandDensity F.X F.m F.φ t x + bandDensity G.X G.m G.φ t x)) :
    ∀ t ∈ Icc 0 H, (W 0-Y 0)/2 ≤ W t-Y t := by
  have hsub : uIcc 0 H ⊆ Icc 0 H := (uIcc_of_le hH).subset
  have hd := (hw.mono hsub).absolutelyContinuousOnInterval.sub
    (hy.mono hsub).absolutelyContinuousOnInterval
  refine gap_from_bands_first (K := 3/2) F G hij hik hH (by norm_num)
    (by linarith) hd (sub_pos.mpr h₀) hy hs hf hg' ?_
  filter_upwards [he] with t ht ht'
  have hb : Y t ≤ W t := sub_nonneg.mp ht'
  obtain ⟨v,w,hy',hw',hv',hw'',hm⟩ := ht hb
  rw [(hw'.sub hy').deriv]
  exact hm.loss hg hσ (by linarith) hb hv' hw''

end Glass
