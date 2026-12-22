import Paper.Sections.BookCredit
import Paper.Sections.BookDebit
import Paper.Sections.BandBounds

/-! Lemma 8.1. Explicit factors for the two principal families and the
ordinary launches. Each credit is propagated with its own exponential
factor, also when the initial mass vanishes. -/
noncomputable section
open MeasureTheory Filter Set
namespace Glass
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H V h B : ℝ}
    (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)
    (P : ℝ → ℝ → CrossingBook ι κ ν)


open Real
def ordinaryExponent (i : κ) :=
  leafCoefficient (d.signedMass (spaceRate P ∘ ld) i) (fun s => ∫ x, (P s x).input i)

structure TotalStrength (C K V : ℝ) : Prop where
  mass : ∀ t ∈ Icc 0 H, a.total t + d.total t + k.total t ≤ V + C*V^2
  bands : TrialBand.BandBounds a d k V
  principalA : ∀ l s t, 0 ≤ s → s ≤ t → t ≤ H →
    a.m l t ≤ exp (K*V) * a.m l s ∧
    ((∀ y ∈ Icc 0 H, ∀ᵐ x, ∀ r, (P y x).payer r ≠ l) → exp (-(K*V)) * a.m l s ≤ a.m l t)
  principalD : ∀ i s t, 0 ≤ s → s ≤ t → t ≤ H →
    ((∀ y ∈ Icc 0 H, ∀ᵐ x, (P y x).w i = 0) → d.m i t ≤ exp (K*V) * d.m i s) ∧
    exp (-(K*V)) * d.m i s ≤ d.m i t
  ordinary : ∀ i s t, 0 ≤ s → s ≤ t → t ≤ H →
    let g := ordinaryExponent d P i
    d.m i t = exp (∫ y in s..t, g y) * d.m i s +
      (∫ x in s..t, exp (∫ y in x..t, g y) * credit P H i x) ∧
    ∀ x ∈ Icc s t, exp (∫ y in x..t, g y) ∈ Icc (exp (-(K*V))) (exp (K*V))

variable {a d k P}
theorem BookTrial.strength (ht : BookTrial a d k P h B)
    (hH : 0 ≤ H) (hV : 0 < V) (hh : 0 < h) (hB : 0 ≤ B)
    (hs : 24*spendCoeff h B*V < 1) (h₀ : a.total 0 + d.total 0 + k.total 0 ≤ V) :
    TotalStrength a d k P (24*spendCoeff h B) (8*(2*B/h)) V := by
  have hm := ht.total hV hh hB hs h₀
  have hb := TrialBand.band_bounds a d k hH hV hs (hm H (right_mem_Icc.mpr hH))
  have fa := fun l => input_factors a d k (fun h => by cases h) (fun h => by cases h) hh hB
    hb.td hb.tk (ht.debitBalance hH l)
  have fd := fun i => input_factors d a k (fun h => by cases h) (fun h => by cases h) hh hB
    hb.ta hb.tk (ht.creditBalance hH i)
  refine ⟨hm,hb,?_,?_,?_⟩
  · intro l s t h₁ h₂ h₃
    have hx := fa l s t h₁ h₂ h₃
    exact ⟨hx.1 rfl,fun hn => (hx.2 (debit_zero P H l hn)).1⟩
  · intro i s t h₁ h₂ h₃
    have hx := fd i s t h₁ h₂ h₃
    exact ⟨fun hn => hx.1 (credit_zero P H i hn),(hx.2 rfl).1⟩
  · intro i s t h₁ h₂ h₃
    exact ((fd i s t h₁ h₂ h₃).2 rfl).2

theorem TotalStrength.initialA {C K : ℝ} (ht : TotalStrength a d k P C K V)
    (hH : 0 ≤ H) (he : exp (K*V) ≤ 2) : a.total H ≤ 2 * ∑ l, a.m l 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  obtain ⟨s,hs,heq,_⟩ := runningMass_attains (a.cont l) (right_mem_Icc.mpr hH)
  rw [heq]
  exact (ht.principalA l 0 s le_rfl hs.1 hs.2).1.trans
    (mul_le_mul_of_nonneg_right he (a.pos l 0 (left_mem_Icc.mpr hH)))

end Glass
