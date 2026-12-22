import Paper.Sections.StationaryAmount

/-! §9.2. Once the d centre has passed the left threshold the two
profiles are separated. The same birth estimate applies already at
that time with the original uniform bound on the integrated rate. -/
open Set MeasureTheory Filter Real
namespace Glass
variable {γ h A K e u v H r s w c τ t x : ℝ} {φ X Y ma md B m R : ℝ → ℝ}

theorem CellCrossing.passed (hc : CellCrossing γ h A e u v H r s w c τ φ X Y ma md B)
    (ht : t ∈ Icc 0 H) (hw : 0 < w) (hy : Y t < c-w) :
    CellCrossing γ h A e u v t r s w c τ φ X Y ma md B := by
  have hτ : τ ≤ t := by
    by_contra! h
    linarith only [hc.ydir ht hc.time h.le,hc.ypos,hy,hw]
  have hsub : Icc 0 t ⊆ Icc 0 H := Icc_subset_Icc_right ht.2
  have hseg : uIcc 0 t ⊆ uIcc 0 H := by
    rwa [uIcc_of_le ht.1,uIcc_of_le (ht.1.trans ht.2)]
  refine ⟨⟨hc.time.1,hτ⟩,hc.xpos,hc.ypos,hc.xdir.mono hsub,hc.ydir.mono hsub,
    hc.xac.mono hseg,hc.yac.mono hseg,
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hc.speed,
    hc.start,?_,hc.radius,ae_restrict_of_ae_restrict_of_subset hsub hc.source⟩
  obtain ⟨hr,hs⟩ := max_le_iff.mp hc.radius
  linarith only [hc.xdir hc.time ht hτ,hc.xpos,hy,hr,hs]

theorem StationaryBalance.passed (hm : StationaryBalance K H m R B) (ht : t ∈ Icc 0 H) :
    StationaryBalance K t m R B := by
  have hsub : Icc 0 t ⊆ Icc 0 H := Icc_subset_Icc_right ht.2
  have hseg : uIcc 0 t ⊆ uIcc 0 H := by
    rwa [uIcc_of_le ht.1,uIcc_of_le (ht.1.trans ht.2)]
  exact ⟨hm.mass.mono hseg,hm.start,hm.rate.mono_set hseg,hm.births.mono_set hseg,
    ae_restrict_of_ae_restrict_of_subset hsub hm.sign,
    ae_restrict_of_ae_restrict_of_subset hsub hm.ode,
    (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun _ => abs_nonneg _) hm.rate.abs).trans hm.bound⟩

theorem stationary_amount_passed (hg : 1 < γ) (hh : 0 < h) (hA : 0 < A)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hφ : IsLeafKernel φ) (hr : 0 < r) (hs : 0 < s)
    (hw : 0 < w) (hx : |x-c| ≤ w)
    (hc : CellCrossing γ h A (exp (-K)) u v H r s w c τ φ X Y ma md B)
    (hm : StationaryBalance K H m R B) (ht : t ∈ Icc 0 H) (hy : Y t < c-w) :
    amountCoeff γ h A K * v^3 * u / w ≤ m t * leafShape φ (2*w) (x-c) :=
  stationary_amount hg hh hA hu hv hφ hr hs hw hx (hc.passed ht hw hy) (hm.passed ht)

end Glass
