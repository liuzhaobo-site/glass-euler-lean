import Paper.Sections.CellSup
import Paper.Sections.EachCharge
import Paper.Sections.MeshSlices

/-! §8.5. The supremum is taken on the integration mesh. Keep the
pointwise row result even if a representative is only specified a.e. -/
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
variable {φ : ℝ → ℝ} {w u z s x C K D : ℝ} {c : ν → ℝ} {J : Finset ι} {O : Finset κ}


def EachPayment (a : TrialBand ι .a H) (d : TrialBand κ .d H)
    (P : ℝ → ℝ → CrossingBook ι κ ν) (c : ν → ℝ) (J : Finset ι)
    (w s x : ℝ) : Prop :=
  ∀ r i, (P s x).kd r i ≠ 0 →
    let l := (P s x).payer r
    l ∈ J ∧ |x-c r| ≤ 2*w ∧ |x-a.X l s-2*√w| ≤ 7*w/2 ∧
    (∃ v ∈ Icc 0 s, ∃ y, (P v y).source r ≠ 0 ∧ |x-y| ≤ 3*w) ∧
    (∀ v y, RoutedAt a d (P v y) c J w v y →
      (P v y).source r ≠ 0 → |x-y| ≤ 3*w) ∧
    ∀ v y, RoutedAt a d (P v y) c J w v y →
      (P v y).dest = r → ∀ l j, (P v y).yad l j ≠ 0 → |x-y| ≤ 3*w

theorem MeshPlan.charges (hm : MeshPlan a d k P c J O φ w)
    (ht : BookTrial a d k P h B) (hk : StationaryFactors k P D V)
    (hr : MeshPlan.RoutedRow a d k P c J w h B s x) (hs : s ∈ Icc 0 H) :
    EachPayment a d P c J w s x := by
  intro r i hn
  obtain ⟨hj,hc,hx,_⟩ := hm.each_charge hr hs r i hn
  exact ⟨hj,hc,hx,hm.each_source ht hk hr hs r i hn⟩

theorem mesh_conclusion (hg : 1 < γ) (hp : p 1 = 0) (hH : 512 ≤ H) :
    ∃ η : ℝ, 0 < η ∧ ∀ V ∈ Icc (0:ℝ) η,
    ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
      {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
      {P : ℝ → ℝ → CrossingBook ι κ ν}
      {U : Path} {A : ℝ → GasMatrix} {v m : ℝ → Labels ι κ ν → ℝ}
      {R : ℝ → Labels ι κ ν → GasMatrix},
      BookMotion a d k γ p U A v m R → MeasurableRows P →
      a.Balances (spaceRate P ∘ la) → d.Balances (spaceRate P ∘ ld) →
      k.Balances (spaceRate P ∘ lk) →
      BookEquations a d k P γ U v R → bandsMass a d k 0 ≤ V →
      ∀ {c : ν → ℝ} {J : Finset ι} {O : Finset κ} {φ : ℝ → ℝ} {w : ℝ},
      MeshPlan a d k P c J O φ w → (∀ l ∈ J, a.m l 0 = compUpdate P H l) →
      (∀ r, c r ∈ Icc (-(1:ℝ)/8) (9/8)) →
      Settled a d k P J w ∧ MeshSlices γ p U a d k ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ᵐ x, EachPayment a d P c J w s x) ∧
      ((∃ i ∉ O, 0 < d.m i 0) →
        |sSup ((fun p : ℝ × ℝ => p.2+p.1/2) '' CellAcoustic a d) - H/4| ≤ 107) := by
  have hH' : 0 ≤ H := by linarith
  obtain ⟨δ,hδ,hs⟩ := mesh_slices hg hp hH
  obtain ⟨η,B,hη,hB,ht⟩ := trial_conclusion hg hp hH'
  refine ⟨min δ η,lt_min hδ hη,?_⟩
  intro V hv ι κ ν _ _ _ a d k P U A v m R hm hw ha hd hk eq h₀ c J O φ w hplan hf hc
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hv.2
  obtain ⟨he,hsl,_⟩ := hs V ⟨hv.1,h₁⟩ hm hw ha hd hk eq h₀ hplan hf hc
  obtain ⟨data,hk'⟩ := MeasurableRows.data a d k hw ha hd hk
  obtain ⟨hu,hb,_,hy,_⟩ := ht V ⟨hv.1,h₂⟩ hm data eq h₀
  have hst := hu.stationaryFactors hk' hb.bands hH' (exp_pos _) hB.le hy
  refine ⟨he,hsl,?_,fun hn => hplan.cell_sup hH hb hn
    (hplan.ceiling hu hb (fun l hl => (he.2.1 l hl).2.2))⟩
  filter_upwards [hplan.good hu,ae_restrict_mem measurableSet_Icc] with s hr hmem
  filter_upwards [hr] with x hx
  exact hplan.charges hu hst hx hmem

end Glass
