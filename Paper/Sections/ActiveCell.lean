import Paper.Sections.SolvedDesignated
import Paper.Sections.CellAllocationSource
import Paper.Sections.DesignatedColumn

/-! §9.2. A designation fixes only the input column, active flag and
destination. The source lower bound follows from the AD equation. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}
variable {φ : ℝ → ℝ} {w c τ C K D δ : ℝ} {l : ι} {i : κ} {r : ν}
    {U : Path} {A : ℝ → GasMatrix} {v m : ℝ → Labels ι κ ν → ℝ}
    {R : ℝ → Labels ι κ ν → GasMatrix}


def ActiveCell (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)
    (P : ℝ → ℝ → CrossingBook ι κ ν) (γ : ℝ) (U : Path) (v : ℝ → Labels ι κ ν → ℝ)
    (R : ℝ → Labels ι κ ν → GasMatrix) (φ : ℝ → ℝ) (w c : ℝ) (l : ι) (i : κ) (r : ν) : Prop :=
  a.φ l = leafShape φ (w^5) ∧ d.φ i = leafShape φ (w^5) ∧
  ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, |x-c| < w/2 →
    a.φ l (x-a.X l t) * d.φ i (x-d.X i t) ≠ 0 →
    (P t x).dest = r ∧ (P t x).D l i = 1 ∧
    ∃ M W Tad Tak Tkd adOn akOn kdOn,
      SliceColumns a d k (P t x) γ t (fun y => stateMatrix γ (U t y)) M ∧
      (P t x).Equations γ (stateMatrix γ (U t x) 0 0) (fun n => bandsQ a d k t n x)
        (v t) (R t) M W Tad Tak Tkd adOn akOn kdOn ∧ adOn l i ∧
      M (ld i) = principalColumn γ 1 (fun y => stateMatrix γ (U t y))
        (fun i j => if i = j then 1 else 0) (fun j => d.m j t)
        (fun j x => d.φ j (x-d.X j t)) i

theorem ActiveCell.allocation (he : ActiveCell a d k P γ U v R φ w c l i r)
    (hg : 1 < γ) (hm : BookMotion a d k γ p U A v m R)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (hV : 0 < V) (hδ : 2*V ≤ δ)
    (ht : BookTrial a d k P (stateMatrix γ p 0 0) B)
    (hw : MeasurableRows P) (hb : bandsMass a d k H ≤ 2*V)
    (hy : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l i, 0 ≤ (P t x).yad l i)
    (hc : UniformColumns γ H V p) (hd : DesignatedMix γ (stateMatrix γ p 0 0) δ C) :
    CellAllocation γ (stateMatrix γ p 0 0) C H w c φ (a.X l) (d.X i)
      (a.m l) (d.m i) (stationaryBirth P r) := by
  apply ht.cell_allocation (exp_pos _) hB hw hy
  have hH' := right_mem_Icc.mpr hH
  have sys := hm.preliminary hH' hV hb
  filter_upwards [he.2.2,ae_restrict_mem measurableSet_Icc] with t hr hmem
  obtain ⟨hz,hx⟩ := hc hH' sys t hmem
  have hb' := (bandsMass_mono a d k hmem hH' hmem.2).trans hb
  filter_upwards [hr] with x hex
  intro h₁ h₂
  obtain ⟨hdes,hflag,M,W,Tad,Tak,Tkd,adOn,akOn,kdOn,hsl,heq,hon,hpr⟩ := hex h₁ (by rw [he.1,he.2.1]; exact h₂)
  have cols := hsl.columns hg hmem hb'
  have G := hm.geometry hg hmem hδ hb' hz (hx x) cols
  refine ⟨hdes,hd G heq cols l i hon hflag ?_ ?_ (designated_column_eq hmem hb' hz i hpr)⟩
  · change a.m l t * a.φ l _ = _
    rw [he.1]
  · change d.m i t * d.φ i _ = _
    rw [he.2.1]

end Glass
