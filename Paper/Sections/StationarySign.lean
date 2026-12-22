import Paper.Sections.StrengthRange

/-! A single strictly positive upper budget suffices for the sign of
the new stationary mass, even if the actual initial total is zero. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H V h B : ℝ}
    (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)
    (P : ℝ → ℝ → CrossingBook ι κ ν)


variable {γ : ℝ} {p : State} {U : Path} {A : ℝ → GasMatrix}
    {v m : ℝ → Labels ι κ ν → ℝ} {R : ℝ → Labels ι κ ν → GasMatrix}

variable {a d k P}

theorem BookEquations.sign {δ : ℝ} (eq : BookEquations a d k P γ U v R)
    (hm : BookMotion a d k γ p U A v m R) (hg : 1 < γ)
    (hH : 0 ≤ H) (hV : 0 < V)
    (hr : StrengthRange γ H (stateMatrix γ p 0 0) B δ V p)
    (he : PointEstimates γ (stateMatrix γ p 0 0) δ B)
    (hb : bandsMass a d k H ≤ 2*V) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l i, 0 ≤ (P t x).yad l i := by
  have hT := right_mem_Icc.mpr hH
  have sys := hm.preliminary hT hV hb
  filter_upwards [ae_restrict_mem measurableSet_Icc,eq] with t ht row
  obtain ⟨hz,hx⟩ := hr.columns hT sys t ht
  have hb' := (bandsMass_mono a d k ht hT ht.2).trans hb
  filter_upwards [row] with x hrow
  obtain ⟨M,W,Tad,Tak,Tkd,adOn,akOn,kdOn,hsl,heq⟩ := hrow
  have cols := hsl.columns hg ht hb'
  have G := hm.geometry hg ht hr.fields hb' hz (hx x) cols
  have hs := (he _ hV.le hr.jumps cols G heq).1
  exact cols.yad_nonneg hg (Real.exp_pos _) G heq hs

theorem TotalStrength.bound {C K : ℝ} (ht : TotalStrength a d k P C K V)
    (hH : 0 ≤ H) (hv : 0 ≤ V) (hs : C*V < 1) :
    bandsMass a d k H ≤ 2*V := by
  unfold bandsMass
  linarith only [ht.mass H (right_mem_Icc.mpr hH),mul_le_mul_of_nonneg_right hs.le hv]

end Glass
