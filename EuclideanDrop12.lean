import ArcPaper12

/-! Keep the original Euclidean norm in (6.8), prior to weakening the derivative
bound in restoreInput. The same auxiliary fixed point and the same entropy samples
are used, and this statement does not select any additional fixed point. -/
noncomputable section
open Set Real MeasureTheory
namespace Glass.Green12
open New12 New12.Trains Reverse12.Weighted.RateMap

variable {n j N : ℕ} {γ b c R V H B L w e : ℝ}
    {E : Type} [NormedAddCommGroup E] {A : Set E}

theorem BackUpdate.euclidean_drop (hn : 0 < n) (hR : 0 ≤ R)
    {u : Coupled n j c b A → Fin (n+1) → ℝ × ℝ} {y : Coupled n j c b A → Locations j n}
    (r : BackUpdate γ b c R V H B L w e n j N A y (arcSamples ∘ u))
    {x : Coupled n j c b A} (hx : combinedMove y r.move x = parameters x)
    {out : CellMeans n} (he : adjacent (midSamples n (r.z x)) = adjacent out) :
    (∀ i, -adjacent out i = -adjacent (midSamples n (r.z x)) i ∧
      pairLength (meanJumps (u x) i) / (c*b) ≤ -adjacent out i) ∧
    ‖adjacent out‖ ≤ R*b^6 ∧
    eVariationOn (middleInterp out) univ ≤ ENNReal.ofReal (R*b^6) := by
  obtain ⟨hy,hm⟩ := (combinedMove_fixed y r.move x).mp hx
  obtain ⟨_,_,_,_,_,_,hd,ha,hv,hr⟩ := r.atFixed x hy hm
  have hout : ‖adjacent out‖ ≤ R*b^6 := by
    rw [← he,PiLp.norm_eq_of_L1]
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ R*b^6)).mp
    refine (variation_means hn (r.z x)).trans ?_
    exact iInf_le_of_le ⟨r.z x,Filter.EventuallyEq.rfl⟩
      ((eVariationOn.mono _ (subset_univ (Ioo 0 1))).trans hv)
  refine ⟨?_,hout,?_⟩
  · intro i
    rw [← he,← arc_step]
    exact ⟨rfl,Fixed12.gap_drop hn r.kpos hd ha hr i⟩
  · refine le_trans ?_ (ENNReal.ofReal_le_ofReal hout)
    rw [strengths_norm]
    have hv' := middleInterp_tv out univ
    simp only [Real.norm_eq_abs] at hv'
    exact hv'

end Glass.Green12

