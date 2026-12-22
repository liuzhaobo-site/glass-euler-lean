import Next.GasTiltMap
import Next.TiltStrict

/-! §6.2. Derivative control for the tilted state at fixed shock parameter. -/
open Real Set
namespace Glass

variable {γ : ℝ}

private theorem stateTilt_c1 (hg : 1 < γ) (b : ℝ) (w : (ℝ × ℝ) × ℝ) :
    ContDiffAt ℝ 1 (stateTilt γ b) w := by
  have ht : ContDiff ℝ 1 (fun z : (ℝ × ℝ) × ℝ =>
      triple (gasTau γ z.1.1 z.2) z.1.2 (exp z.1.1)) := by
    apply (contDiff_piLp _).mpr
    intro i
    fin_cases i
    · exact ((contDiff_snd.sub contDiff_fst.fst).div_const γ).exp
    · exact contDiff_fst.snd
    · exact contDiff_fst.fst.exp
  have hu : ContDiff ℝ 1 (fun z : (ℝ × ℝ) × ℝ => gasState γ z.1.1 z.1.2 z.2) :=
    ((conserved_smooth γ).of_le (by decide)).comp ht
  exact (gammaFlux_regular hg (gasState_physical hg w.1.1 w.1.2 w.2) b).comp w hu.contDiffAt

theorem stateTilt_diff (hg : 1 < γ) (b : ℝ) (w : (ℝ × ℝ) × ℝ) :
    DifferentiableAt ℝ (stateTilt γ b) w :=
  (stateTilt_c1 hg b w).differentiableAt one_ne_zero

theorem stateTilt_derivative (hg : 1 < γ) (b : ℝ) {K : Set State} (hk : IsCompact K)
    (hp : ∀ u ∈ K, Physical γ u) :
    ∃ L : ℝ, 0 < L ∧ ∀ u ∈ K,
      ‖fderiv ℝ (stateTilt γ b) ((log (pressure γ u),u 1),entropy γ u)‖ ≤ L := by
  have hc : ContinuousOn (fun u : State => ((log (pressure γ u),u 1),entropy γ u)) K := by
    have hq := ((pressure_smooth γ).log (fun _ h => h.2.ne')).continuousOn
    have hv := (EuclideanSpace.proj 1 : State →L[ℝ] ℝ).continuous
    exact ((hq.mono hp).prodMk hv.continuousOn).prodMk ((entropy_smooth hg).continuousOn.mono hp)
  have hd : Continuous (fderiv ℝ (stateTilt γ b)) :=
    continuous_iff_continuousAt.mpr fun w => (stateTilt_c1 hg b w).continuousAt_fderiv one_ne_zero
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn (hd.comp_continuousOn hc)
  exact ⟨max 1 M,lt_of_lt_of_le one_pos (le_max_left _ _),
    fun u hu => (hM u hu).trans (le_max_right _ _)⟩

end Glass
