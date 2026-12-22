import Paper.Sections.BookCompensator

/-! §8.5. Sign and future liability for every label at a fixed point
of the mass coordinate of (8.8). -/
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

def FixedDebits (a : TrialBand ι .a H) (P : ℝ → ℝ → CrossingBook ι κ ν)
    (J : Finset ι) : Prop :=
  (∀ l ∈ J, a.m l 0 = max (runningDebit P H l H - runningGain P l H) 0) ∧
  (∀ l ∉ J, ∀ᵐ y ∂volume.restrict (Icc 0 H), ∀ᵐ x, (P y x).charge l = 0)

def ExactMass (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)
    (P : ℝ → ℝ → CrossingBook ι κ ν) : Prop :=
  ∀ t ∈ Icc 0 H, (∀ l, a.m l t = a.signedMass (spaceRate P ∘ la) l t) ∧
    (∀ i, d.m i t = d.signedMass (spaceRate P ∘ ld) i t) ∧
    ∀ r, k.m r t = k.signedMass (spaceRate P ∘ lk) r t

theorem BookTrial.future (ht : BookTrial a d k P h B) (l : ι) {t : ℝ}
    (hm : t ∈ Icc 0 H) :
    runningDebit P H l H - runningDebit P H l t = ∫ s in Icc t H, debit P H l s := by
  have hi := ht.debit_integrable l
  have h₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hm.1).mpr
    (hi.mono_set (Icc_subset_Icc_right hm.2))
  have h₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hm.2).mpr
    (hi.mono_set (Icc_subset_Icc_left hm.1))
  unfold runningDebit
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,add_sub_cancel_left,
    intervalIntegral.integral_of_le hm.2, integral_Icc_eq_integral_Ioc]

theorem fixed_balances (hg : 1 < γ) (hp : p 1 = 0) (hH : 0 ≤ H) :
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
      ∀ J : Finset ι, FixedDebits a P J →
      ExactMass a d k P ∧ ∀ l ∈ J, a.signedMass (spaceRate P ∘ la) l H = 0 ∧
        a.m l H = 0 ∧ ∀ t ∈ Icc 0 H, a.m l t ≤ ∫ s in Icc t H, debit P H l s := by
  obtain ⟨η,B,hη,hB,hu⟩ := trial_conclusion hg hp hH
  have hh : 0 < stateMatrix γ p 0 0 := exp_pos _
  refine ⟨η,hη,?_⟩
  intro V hv ι κ ν _ _ _ a d k P U A v m R hm hw ha hd hk eq h₀ J hf
  obtain ⟨data,hk'⟩ := MeasurableRows.data a d k hw ha hd hk
  obtain ⟨ht,hs,_,hy,_⟩ := hu V hv hm data eq h₀
  have hn := ht.nonnegative hk' hs.bands hH hh hB.le hy
  have hf' := fun l hl => ht.fixed hs.bands hH hh hB.le l (hf.1 l hl)
  constructor
  · intro t ht'
    obtain ⟨ha',hd',hk''⟩ := hn t ht'
    refine ⟨fun l => ?_,fun i => ((d.signed_balance hd hH i).2.2.1 t ht').trans
        (max_eq_left (hd' i)),fun r => ((k.signed_balance hk hH r).2.2.1 t ht').trans
        (max_eq_left (hk'' r))⟩
    by_cases hl : l ∈ J
    · exact ((hf' l hl).2 t ht').1
    exact ((a.signed_balance ha hH l).2.2.1 t ht').trans (max_eq_left (ha' l (hf.2 l hl)))
  intro l hl
  obtain ⟨hz,hf''⟩ := hf' l hl
  exact ⟨hz,(hf'' H (right_mem_Icc.mpr hH)).1.trans hz,fun t ht' =>
    (hf'' t ht').2.2.trans_eq (ht.future l ht')⟩

end Glass
