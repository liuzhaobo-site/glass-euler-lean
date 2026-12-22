import Paper.Sections.BookQuadratic
import Paper.Sections.BookMotion

/-! (7.6). Turn a single active or inactive system at a spatial point
into both the cost input and the quadratic stationary source bound. -/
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

variable {a d k}

theorem BookMotion.geometry (hm : BookMotion a d k γ p U A v m R)
    (hg : 1 < γ) {t : ℝ} (ht : t ∈ Icc 0 H)
    {δ h₀ : ℝ} (hδ : 2*V ≤ δ) (hb : bandsMass a d k t ≤ 2*V)
    (hz : ColumnControl γ V h₀ (fun y => stateMatrix γ (U t y)))
    {x : ℝ} (hx : stateMatrix γ (U t x) 0 0 ∈ Icc (h₀/2) (2*h₀))
    {F : CrossingBook ι κ ν} {M : Labels ι κ ν → GasMatrix}
    (hc : F.Columns γ V (fun y => stateMatrix γ (U t y)) M) :
    F.Geometry γ h₀ δ (stateMatrix γ (U t x) 0 0) V (fun y => stateMatrix γ (U t y))
      (fun n => bandsQ a d k t n x) (m t) (R t) M := by
  obtain ⟨ha,hd⟩ := hm.fields ht hb
  refine ⟨hc.weight,hc.flag,hx,fun n => (bandsQ_spec a d k ht n).2.1 x,?_,?_,
    fun r => (hm.fixed t ht r).1,hz,?_,⟨0,0,hc.out⟩,?_,hc.stationary⟩
  · intro l
    exact ⟨(abs_of_nonneg (ha l).1).trans_le ((ha l).2.trans hδ),(hm.left t ht l).2⟩
  · intro i
    exact ⟨(abs_of_nonneg (hd i).1).trans_le ((hd i).2.trans hδ),(hm.right t ht i).2⟩
  · intro l
    obtain ⟨_,hl⟩ := hc.left l
    exact ⟨_,_,hl⟩
  · intro i
    obtain ⟨_,hi⟩ := hc.input hg i
    exact ⟨_,_,hi⟩

/-- The threshold and coefficient do not depend on any discretization,
state path, time horizon or cardinality. -/
def PointEstimates (γ h₀ δ B : ℝ) : Prop :=
  ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] (F : CrossingBook ι κ ν)
    {h V : ℝ} {Z : ℝ → GasMatrix} {q v Rv : Labels ι κ ν → ℝ}
    {R M : Labels ι κ ν → GasMatrix} {U : ι → ν → GasMatrix}
    {Tad : ι → κ → GasMatrix} {Tak : ι → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}
    {adOn : ι → κ → Prop} {akOn : ι → ν → Prop} {kdOn : ν → κ → Prop},
    0 ≤ V → 2*V ≤ 1/2 → F.Columns γ V Z M →
    F.Geometry γ h₀ δ h V Z q Rv R M →
    F.Equations γ h q v R M U Tad Tak Tkd adOn akOn kdOn →
    F.Rules h₀ B (q ∘ la) (q ∘ ld) (q ∘ lk) M Tad Tak Tkd ∧
    ∀ l i, |F.yad l i| ≤ (32*shockCoeff γ*(2*B/h₀)*V^2) * (q (la l) * q (ld i))

theorem point_estimates (hg : 1 < γ) (hh : 0 < h) :
    ∃ δ B, 0 < δ ∧ 0 < B ∧ PointEstimates γ h δ B := by
  obtain ⟨δ,_,B,hδ,_,hB,hr⟩ := book_realize hg hh
  refine ⟨δ,B,hδ,hB,?_⟩
  intro ι κ ν _ _ _ F w V Z q v Rv R M U Tad Tak Tkd adOn akOn kdOn hv hs hc G E
  have hu := (hr F G E).1
  exact ⟨hu,hc.yad_bound hg hh hB.le hv hs G E hu⟩

end Glass
