import Paper.Sections.FreezeSystem
import Paper.Sections.BookSlice
import Paper.Sections.PointEstimates

/-! (7.6) on an evolving interval. The coefficient estimates apply
on every prefix with total running mass at most 2V. -/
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

def BookEquations (γ : ℝ) (U : Path) (v : ℝ → Labels ι κ ν → ℝ)
    (R : ℝ → Labels ι κ ν → GasMatrix) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x,
    ∃ M W Tad Tak Tkd adOn akOn kdOn,
      SliceColumns a d k (P t x) γ t (fun y => stateMatrix γ (U t y)) M ∧
      (P t x).Equations γ (stateMatrix γ (U t x) 0 0) (fun n => bandsQ a d k t n x)
        (v t) (R t) M W Tad Tak Tkd adOn akOn kdOn

def UniformColumns (γ H V : ℝ) (p : State) : Prop :=
  ∀ {Λ : Type} [Fintype Λ] {U : Path} {A : ℝ → GasMatrix} {q : ℝ → Λ → ℝ → ℝ}
    {v : ℝ → Λ → ℝ} {R : ℝ → Λ → GasMatrix} {J T : ℝ},
    T ∈ Icc 0 H → TrialSystem γ T V J p U A q v R →
    ∀ t ∈ Icc 0 T, ColumnControl γ V (stateMatrix γ p 0 0) (fun x => stateMatrix γ (U t x)) ∧
    ∀ x, stateMatrix γ (U t x) 0 0 ∈ Icc (stateMatrix γ p 0 0/2) (2*stateMatrix γ p 0 0)

theorem uniform_columns (hg : 1 < γ) (hp : p 1 = 0) (hH : 0 ≤ H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V ∈ Icc (0:ℝ) δ, UniformColumns γ H V p := by
  obtain ⟨δ,hd,hc⟩ := system_control_prefix hg hp hH
  refine ⟨δ,hd,?_⟩
  intro V hv Λ inst U A q v R J T ht sys
  exact hc V hv T ht sys

variable {a d k P}
theorem BookEquations.prefix {δ T : ℝ} (eq : BookEquations a d k P γ U v R)
    (hm : BookMotion a d k γ p U A v m R)
    (hg : 1 < γ) (hV : 0 < V) (hs : 2*V ≤ 1/2)
    (hc : UniformColumns γ H V p)
    (he : PointEstimates γ (stateMatrix γ p 0 0) δ B) (hδ : 2*V ≤ δ)
    (hT : T ∈ Icc 0 H) (hb : bandsMass a d k T ≤ 2*V) :
    BookRows (a.before hT) (d.before hT) (k.before hT) P (stateMatrix γ p 0 0) B ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x, ∀ l i, |(P t x).yad l i| ≤
      (32*shockCoeff γ*(2*B/(stateMatrix γ p 0 0))*V^2) *
      (a.labelDensity t x l * d.labelDensity t x i) := by
  have sys := hm.preliminary hT hV hb
  have hsub : Icc 0 T ⊆ Icc 0 H := Icc_subset_Icc_right hT.2
  unfold BookRows
  rw [← eventually_and]
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset hsub eq] with t ht hrow
  obtain ⟨hz,hx⟩ := hc hT sys t ht
  have hb' := (bandsMass_mono a d k (hsub ht) hT ht.2).trans hb
  rw [← eventually_and]
  filter_upwards [hrow] with x hrow'
  obtain ⟨M,W,Tad,Tak,Tkd,adOn,akOn,kdOn,hsl,heq⟩ := hrow'
  have cols := hsl.columns hg (hsub ht) hb'
  have G := hm.geometry hg (hsub ht) hδ hb' hz (hx x) cols
  obtain ⟨hr,hy⟩ := he _ hV.le hs cols G heq
  exact ⟨⟨M,Tad,Tak,Tkd,hr⟩,hy⟩

end Glass
