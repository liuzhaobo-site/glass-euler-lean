import Paper.Sections.BookCellCrossing
import Paper.Sections.BookStationaryBalance
import Paper.Sections.CellAllocationSource

/-! §9.2. Use a uniform exponent for both principal inputs and the
receiving stationary label. Their actual rate bounds need not coincide. -/
open Set MeasureTheory Filter Real
namespace Glass

variable {γ h₀ A K V u v H r s w c τ : ℝ} {φ X Y ma md B : ℝ → ℝ}

theorem CellCrossing.weaken
    (h : CellCrossing γ h₀ A (exp (-(K*V))) u v H r s w c τ φ X Y ma md B)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hK : K*V ≤ 1) :
    CellCrossing γ h₀ A (exp (-1)) u v H r s w c τ φ X Y ma md B := by
  refine ⟨h.time,h.xpos,h.ypos,h.xdir,h.ydir,h.xac,h.yac,h.speed,h.start,h.finish,h.radius,?_⟩
  have he : exp (-1) ≤ exp (-(K*V)) := exp_le_exp.mpr (neg_le_neg hK)
  filter_upwards [h.source] with t ht
  exact ⟨(mul_le_mul_of_nonneg_right he hu).trans ht.1,
    (mul_le_mul_of_nonneg_right he hv).trans ht.2.1,ht.2.2⟩

section Pair
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν} {C h b : ℝ} {l : ι} {i : κ}

/-- The two hypotheses of stationary_amount with K = 1 for the
actual masses, stationary exponent and accumulated spatial source. -/
theorem BookTrial.cell_pair (ht : BookTrial a d k P h b)
    (hm : StationaryMeasurable P H) (hh : 0 < h) (hb : 0 ≤ b)
    (hy : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l i, 0 ≤ (P t x).yad l i)
    (hs : TotalStrength a d k P C K V) (hf : PrincipalFactors a d P K V)
    (hv : 2*V ≤ 1/2) (hK : K*V ≤ 1) (hk : 8*(36*b)*V ≤ 1)
    (hn : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, (P t x).charge l = 0)
    (ha : AcousticBand H (-1) (a.X l)) (hd : AcousticBand H 1 (d.X i))
    (hw : w ∈ Ioc (0:ℝ) (1/16)) (hH : 512 ≤ H)
    (hτ : τ ∈ Icc 0 H) (hτ' : |τ-H/2| ≤ 200) (hx : a.X l τ = c) (hz : d.X i τ = c)
    (r : ν) (hr : CellAllocation γ h A H w c φ (a.X l) (d.X i) (a.m l) (d.m i)
      (stationaryBirth P r)) :
    CellCrossing γ h A (exp (-1)) (a.m l 0) (d.m i 0) H (w^5) (w^5) w c τ φ
      (a.X l) (d.X i) (a.m l) (d.m i) (stationaryBirth P r) ∧
    StationaryBalance 1 H (k.m r) (stationaryExponent k P r) (stationaryBirth P r) := by
  have ht₀ := hτ.1.trans hτ.2
  have hc := hs.cell_crossing_ae hf hv hn ha hd hw hH hτ hτ' hx hz hr
  exact ⟨hc.weaken (a.pos l 0 (left_mem_Icc.mpr ht₀)) (d.pos i 0 (left_mem_Icc.mpr ht₀)) hK,
    ht.stationary_balance_of_le hm hs.bands ht₀ hh hb hy hk r⟩

/-- Direct per-cell output from the active designated row. No lower
bound on a stationary mass or on an overlap integral is assumed. -/
theorem BookTrial.cell_amount (ht : BookTrial a d k P h b)
    (hm : MeasurableRows P) (hg : 1 < γ) (hh : 0 < h) (hb : 0 ≤ b) (hA : 0 < A)
    (hy : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l i, 0 ≤ (P t x).yad l i)
    (hs : TotalStrength a d k P C K V) (hf : PrincipalFactors a d P K V)
    (hv : 2*V ≤ 1/2) (hK : K*V ≤ 1) (hk : 8*(36*b)*V ≤ 1)
    (hn : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, (P t x).charge l = 0)
    (ha : AcousticBand H (-1) (a.X l)) (hd : AcousticBand H 1 (d.X i))
    (hw : w ∈ Ioc (0:ℝ) (1/16)) (hH : 512 ≤ H)
    (hτ : τ ∈ Icc 0 H) (hτ' : |τ-H/2| ≤ 200) (hx : a.X l τ = c) (hz : d.X i τ = c)
    (r : ν) (hφ : IsLeafKernel φ)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, |x-c| < w/2 →
      leafShape φ (w^5) (x-a.X l t) * leafShape φ (w^5) (x-d.X i t) ≠ 0 →
      (P t x).dest = r ∧ DesignatedRow γ h A (a.m l t) (d.m i t)
        (leafShape φ (w^5) (x-a.X l t)) (leafShape φ (w^5) (x-d.X i t)) ((P t x).yad l i))
    {y : ℝ} (hnear : |y-c| ≤ w) :
    amountCoeff γ h A 1 * (d.m i 0)^3 * a.m l 0 / w ≤
      k.m r H * leafShape φ (2*w) (y-c) := by
  have ht₀ := left_mem_Icc.mpr (hτ.1.trans hτ.2)
  obtain ⟨hc,hbal⟩ := ht.cell_pair (hm.data a d k ht.ba ht.bd ht.bk).2 hh hb hy
    hs hf hv hK hk hn ha hd hw hH hτ hτ' hx hz r (ht.cell_allocation hh hb hm hy l i r hr)
  exact stationary_amount hg hh hA (a.pos l 0 ht₀) (d.pos i 0 ht₀) hφ
    (pow_pos hw.1 5) (pow_pos hw.1 5) hw.1 hnear hc hbal

end Pair
end Glass
