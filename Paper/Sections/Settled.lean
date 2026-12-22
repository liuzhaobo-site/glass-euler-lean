import Paper.Sections.MeshStart
import Paper.Sections.JointHit
import Paper.Sections.MeshSup

/-! §8.5. Full signed balances and spacetime localization under (8.8).
The time of a payment is arbitrary outside the null exceptional set of
the trial equations. Its stationary input is traced to an actual AD row. -/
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


def Settled (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)
    (P : ℝ → ℝ → CrossingBook ι κ ν) (J : Finset ι) (w : ℝ) : Prop :=
  ExactMass a d k P ∧
    (∀ l ∈ J, a.signedMass (spaceRate P ∘ la) l H = 0 ∧
      a.m l H = 0 ∧ ∀ t ∈ Icc 0 H, a.m l t ≤ ∫ s in Icc t H, debit P H l s) ∧
    ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l, (P s x).charge l ≠ 0 →
      |x-a.X l s-2*√w| ≤ 7*w/2 ∧ ∃ r, (P s x).payer r = l ∧
        ∃ v ∈ Icc 0 s, ∃ y, |x-y| ≤ 3*w ∧ (P v y).source r ≠ 0 ∧
          ∃ l' i, 0 < a.labelDensity v y l' ∧ 0 < d.labelDensity v y i

theorem settled (hg : 1 < γ) (hp : p 1 = 0) (hH : 0 ≤ H) :
    let h := stateMatrix γ p 0 0
    ∃ η B C K : ℝ, 0 < η ∧ 0 < B ∧ 0 < C ∧ 0 < K ∧ ∀ V ∈ Icc (0:ℝ) η,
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
      BookTrial a d k P h B ∧ TotalStrength a d k P C K V ∧ Settled a d k P J w := by
  intro h
  have hh : 0 < h := exp_pos _
  obtain ⟨δ,hδ,hf⟩ := fixed_balances hg hp hH
  obtain ⟨η,B,hη,hB,ht⟩ := trial_conclusion hg hp hH
  have hc : 0 < spendCoeff h B := by unfold spendCoeff; positivity
  refine ⟨min δ η,B,24*spendCoeff h B,8*(2*B/h),by positivity,hB,by positivity,by positivity,?_⟩
  intro V hv ι κ ν _ _ _ a d k P U A v m R hm hw ha hd hk eq h₀ c J O φ w hplan hfix
  have hV := le_min_iff.mp hv.2
  obtain ⟨data,hk'⟩ := MeasurableRows.data a d k hw ha hd hk
  obtain ⟨hu,hs,_,hy,_⟩ := ht V ⟨hv.1,hV.2⟩ hm data eq h₀
  have hst := hu.stationaryFactors hk' hs.bands hH hh hB.le hy
  obtain ⟨he,hend⟩ := hf V ⟨hv.1,hV.1⟩ hm hw ha hd hk eq h₀ J (hplan.fixed hfix)
  refine ⟨hu,hs,he,hend,?_⟩
  filter_upwards [hplan.good hu,ae_restrict_mem measurableSet_Icc] with s hr hmem
  filter_upwards [hr] with x hx
  exact hplan.paid hu hst hx hmem

end Glass
