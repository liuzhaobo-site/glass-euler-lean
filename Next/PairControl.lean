import Paper.Sections.BookEquations
import Paper.Sections.SpatialTrial
import Paper.Sections.AcousticMotion

/-! §§7.3–7.4. Geometry and speed separation before solving the allocation
equations. The terminal running mass bounds every earlier running mass. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V : ℝ} {p : State} {U : Path} {A : ℝ → GasMatrix}
    {ι κ ν : Type} [Fintype κ] [Fintype ν]

section
variable [Fintype ι] {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {v m : ℝ → Labels ι κ ν → ℝ} {R : ℝ → Labels ι κ ν → GasMatrix}

theorem BookMotion.pair_control (hm : BookMotion a d k γ p U A v m R)
    (hH : 0 ≤ H) (hc : UniformColumns γ H V p) (hb : bandsMass a d k H ≤ 2*V) :
    ∀ t ∈ Icc 0 H, ColumnControl γ V (stateMatrix γ p 0 0) (fun x => stateMatrix γ (U t x)) ∧
      ∀ x, stateMatrix γ (U t x) 0 0 ∈ Icc (stateMatrix γ p 0 0/2) (2*stateMatrix γ p 0 0) := by
  have ht := right_mem_Icc.mpr hH
  by_cases hV : 0 < V
  · exact hc ht (hm.preliminary ht hV hb)
  refine hc ht (hm.system (J := 0) ht hb ?_)
  intro t h
  rw [zero_mul]
  refine le_trans (Finset.sum_le_sum ?_)
    ((bandsQ_mass a d k h).trans ((bandsMass_mono a d k h ht h.2).trans
      (hb.trans (by linarith only [hV]))))
  intro i _
  split
  · exact le_rfl
  exact integral_nonneg (bandsQ_spec a d k h i).2.1

theorem BookMotion.pair_geometry (hm : BookMotion a d k γ p U A v m R)
    (hg : 1 < γ) (hH : 0 ≤ H) (hc : UniformColumns γ H V p) (hb : bandsMass a d k H ≤ 2*V)
    {δ : ℝ} (hδ : 2*V ≤ δ) {t : ℝ} (ht : t ∈ Icc 0 H) (x : ℝ)
    {P : CrossingBook ι κ ν} {M : Labels ι κ ν → GasMatrix}
    (hs : SliceColumns a d k P γ t (fun y => stateMatrix γ (U t y)) M) :
    P.Geometry γ (stateMatrix γ p 0 0) δ (stateMatrix γ (U t x) 0 0) V
      (fun y => stateMatrix γ (U t y)) (fun i => bandsQ a d k t i x) (m t) (R t) M := by
  obtain ⟨hz,hx⟩ := hm.pair_control hH hc hb t ht
  have hb' := (bandsMass_mono a d k ht (right_mem_Icc.mpr hH) ht.2).trans hb
  exact hm.geometry hg ht hδ hb' hz (hx x) (hs.columns hg ht hb')

end

variable {L : ℕ} {a : TrialBand (Fin L) .a H} {d : TrialBand κ .d H}
    {k : TrialBand ν .k H} {v : ℝ → Labels (Fin L) κ ν → ℝ}

omit [Fintype ν] in
/-- The acoustic bounds are needed for the upper bound of three on
opposing speeds. The wider trial bands alone would allow four. -/
theorem pair_speeds (ha : ∀ l, AcousticBand H (-1) (a.X l))
    (hd : ∀ i, AcousticBand H 1 (d.X i))
    (hv : v =ᵐ[volume.restrict (Icc 0 H)] spatialSpeed a d k) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H),
      (∀ l i, v t (la l) - v t (ld i) ∈ Icc (1/2:ℝ) 3) ∧
      (∀ l r, v t (la l) - v t (lk r) ∈ Icc (1/2:ℝ) 3) ∧
      (∀ r i, v t (lk r) - v t (ld i) ∈ Icc (1/2:ℝ) 3) := by
  have hb (n : Labels (Fin L) κ ν) {ε : ℝ}
      (h : AcousticBand H ε (fun t => bandsCenter a d k t n)) :
      ∀ᵐ t ∂volume.restrict (Icc 0 H), |v t n + ε| < 1/2 := by
    filter_upwards [hv,h,spatialSpeed_deriv (a := a) (d := d) (k := k) n] with t he ht hs
    obtain ⟨s,h₁,h₂⟩ := ht
    rw [he,hs.unique h₂]
    exact h₁
  have h₁ : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ l, |v t (la l) + (-1)| < 1/2 :=
    ae_all_iff.mpr (fun l => hb (la l) (ha l))
  have h₂ : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ i, |v t (ld i) + 1| < 1/2 :=
    ae_all_iff.mpr (fun i => hb (ld i) (hd i))
  filter_upwards [h₁,h₂,hv] with t hl hr he
  have hk (r) : v t (lk r) = 0 := by rw [he]; rfl
  refine ⟨?_,?_,?_⟩
  · intro l i
    constructor <;> linarith only [abs_lt.mp (hl l),abs_lt.mp (hr i)]
  · intro l r
    constructor <;> linarith only [abs_lt.mp (hl l),hk r]
  · intro r i
    constructor <;> linarith only [abs_lt.mp (hr i),hk r]

end Glass
