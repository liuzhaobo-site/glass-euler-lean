import Paper.Sections.Motion
import Paper.Sections.GroupCut
import Paper.Sections.CutMeasurable

/-! (8.6). The class estimates and the time integrals use the same
ordered gap array. In the partial derivative the masses stay fixed. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

def GroupBounds {N : ℕ} (γ C : ℝ) (H₀ : ℝ → ℝ) (w : ℝ)
    (Y m : Fin N → ℝ) (t : ℝ) (a : Fin N) : Prop :=
    let p := groupWeight H₀ w Y
    let M := activeMass (p t) m a
    let I := groupClass H₀ w Y t a
    (∑ i : I, m i.val * ‖deriv (fun s => shockField γ (-1)
        (blendMass (p s) m i.val)) t‖) ≤
        C*M*(∑ i : I, ∑ j : I, if i < j then
          m i.val*m j.val*|deriv (fun s => p s i.val j.val) t| else 0) ∧
    (∑ i : I, m i.val * ‖shockField γ (-1) (blendMass (p t) m i.val) -
        shockField γ (-1) M‖) ≤
        C*M*(∑ i : I, ∑ j : I, if i < j then
          m i.val*m j.val*|p t i.val j.val - 1| else 0)

theorem cutBound {H₀ : ℝ → ℝ} (hg : 1 < γ) (hp : p 1 = 0) (hH : 0 ≤ H)
    (hc : IsCutProfile H₀) :
    ∃ η C D : ℝ, 0 < η ∧ 0 < C ∧ 0 < D ∧ ∀ V ∈ Icc (0:ℝ) η,
    ∀ {N : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
      {a : TrialBand (Fin N) .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
      {P : ℝ → ℝ → CrossingBook (Fin N) κ ν}
      {U : Path} {A : ℝ → GasMatrix} {v m : ℝ → Labels (Fin N) κ ν → ℝ}
      {R : ℝ → Labels (Fin N) κ ν → GasMatrix},
      BookMotion a d k γ p U A v m R → TrialData a d k P →
      BookEquations a d k P γ U v R → bandsMass a d k 0 ≤ V →
      ∀ w : ℝ, 0 < w →
      let Y := fun i => a.X i 0
      let q := groupWeight H₀ w Y
      let b := fun t i => a.m i t
      (∀ t ∈ Icc 0 H, ∀ l, GroupBounds γ C H₀ w Y (b t) t l) ∧
      IntegrableOn (cutSpeedSum γ q b) (Ioo 0 H) ∧
      (∫ t in Ioo 0 H, cutSpeedSum γ q b t) ≤ D*V^3 ∧
      IntegrableOn (cutGapSum γ q b) (Ioo 0 H) ∧
      (∫ t in Ioo 0 H, cutGapSum γ q b t) ≤ D*√w*V^3 := by
  obtain ⟨η,_,_,_,hη,_,_,_,hu⟩ := total hg hp hH
  obtain ⟨C,hC,hs⟩ := group_cut hg
  obtain ⟨D,hD,ht⟩ := cut_bound hg hc
  refine ⟨min η (1/2),C,D,lt_min hη (by norm_num),hC,hD,?_⟩
  intro V hv N κ ν _ _ a d k P U A v m R hm hd eq h₀ w hw Y q b
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hv.2
  have hV : 2*V ≤ 1 := by linarith only [h₂]
  have ha := (hu V ⟨hv.1,h₁⟩ hm hd eq h₀).1.bands.ta
  refine ⟨?_, ht w hw V H hV hH (orderedGap Y) a ha⟩
  intro t hx l
  have hn (i) : 0 ≤ b t i := a.pos i t hx
  apply hs hc hw Y (b t) t l hn
  refine le_trans (Finset.sum_le_sum ?_) (ha.trans hV)
  intro j _
  have hr := a.running (right_mem_Icc.mpr hH) j
  split
  · exact hr.2 t hx
  exact hr.1

end Glass
