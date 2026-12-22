import Paper.Sections.BookEquations

/-! Multiplicative bounds on the principal labels. The absence of a
charge or birth is required only for almost every time and spatial point. -/
open Set MeasureTheory Filter Real
namespace Glass
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H h B C V : ℝ}

omit [Fintype ν] in
theorem InputBalance.congr {i j j₂ : SpeedBand} {U : TrialBand ν i H}
    {F : TrialBand ι j H} {G : TrialBand κ j₂ H} {l : ν}
    {M b c b' c' : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hm : InputBalance U F G h B l M b c u)
    (hb : b =ᵐ[volume.restrict (Icc 0 H)] b') (hc : c =ᵐ[volume.restrict (Icc 0 H)] c') :
    InputBalance U F G h B l M b' c' u := by
  refine ⟨hm.ac,hm.init,hm.mass,hm.birth.integrable.congr hb,?_,hm.meas,hm.split,?_⟩
  · filter_upwards [hm.positive,hb,hc] with t ht h₁ h₂
    rwa [← h₁,← h₂]
  · filter_upwards [hm.law,hb,hc] with t ht h₁ h₂
    rwa [← h₁,← h₂]

def PrincipalFactors (a : TrialBand ι .a H) (d : TrialBand κ .d H)
    (P : ℝ → ℝ → CrossingBook ι κ ν) (K V : ℝ) : Prop :=
  (∀ l s t, 0 ≤ s → s ≤ t → t ≤ H →
    a.m l t ≤ exp (K*V) * a.m l s ∧
    ((∀ᵐ y ∂volume.restrict (Icc 0 H), ∀ᵐ x, (P y x).charge l = 0) →
      exp (-(K*V)) * a.m l s ≤ a.m l t)) ∧
  (∀ i s t, 0 ≤ s → s ≤ t → t ≤ H →
    exp (-(K*V)) * d.m i s ≤ d.m i t ∧
    ((∀ᵐ y ∂volume.restrict (Icc 0 H), ∀ᵐ x, (P y x).birth i = 0) →
      d.m i t ≤ exp (K*V) * d.m i s))

variable {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}

theorem BookTrial.principals (ht : BookTrial a d k P h B)
    (hs : TotalStrength a d k P C (8*(2*B/h)) V)
    (hH : 0 ≤ H) (hh : 0 < h) (hB : 0 ≤ B) :
    PrincipalFactors a d P (8*(2*B/h)) V := by
  constructor
  · intro l s t h₁ h₂ h₃
    refine ⟨(hs.principalA l s t h₁ h₂ h₃).1,?_⟩
    intro hl
    have hc : debit P H l =ᵐ[volume.restrict (Icc 0 H)] 0 := by
      filter_upwards [hl,ae_restrict_mem measurableSet_Icc] with y hy hy'
      rw [debit,indicator_of_mem hy',Pi.zero_apply]
      exact integral_eq_zero_of_ae hy
    have h := input_factors a d k (fun h => by cases h) (fun h => by cases h)
      hh hB hs.bands.td hs.bands.tk ((ht.debitBalance hH l).congr EventuallyEq.rfl hc)
    exact ((h s t h₁ h₂ h₃).2 rfl).1
  · intro i s t h₁ h₂ h₃
    refine ⟨(hs.principalD i s t h₁ h₂ h₃).2,?_⟩
    intro hi
    have hb : credit P H i =ᵐ[volume.restrict (Icc 0 H)] 0 := by
      filter_upwards [hi,ae_restrict_mem measurableSet_Icc] with y hy hy'
      rw [credit,indicator_of_mem hy',Pi.zero_apply]
      exact integral_eq_zero_of_ae hy
    have h := input_factors d a k (fun h => by cases h) (fun h => by cases h)
      hh hB hs.bands.ta hs.bands.tk ((ht.creditBalance hH i).congr hb EventuallyEq.rfl)
    exact (h s t h₁ h₂ h₃).1 rfl

end Glass
