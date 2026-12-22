import Paper.Sections.BookEquations

/-! The zero strength case of the mass estimates. The book and the three
bands are fixed as the positive trial upper bounds decrease to zero. -/
open Set
namespace Glass
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H h B : ℝ}
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}

private theorem zero_of_small_bound {δ x : ℝ} (hδ : 0 < δ)
    (hx : ∀ V ∈ Ioc (0:ℝ) δ, x ≤ 2*V) : x ≤ 2*0 := by
  by_contra! h
  have hv : min δ (x/4) ∈ Ioc (0:ℝ) δ :=
    ⟨lt_min hδ (by linarith),min_le_left _ _⟩
  linarith only [h,hx _ hv,min_le_right δ (x/4)]

theorem strength_zero {δ : ℝ} (hδ : 0 < δ) (hH : 0 ≤ H) (hh : 0 < h) (hB : 0 ≤ B)
    (hp : ∀ V ∈ Ioc (0:ℝ) δ, BookTrial a d k P h B ∧
      TotalStrength a d k P (24*spendCoeff h B) (8*(2*B/h)) V) :
    BookTrial a d k P h B ∧ TotalStrength a d k P (24*spendCoeff h B) (8*(2*B/h)) 0 := by
  have ht := (hp δ (right_mem_Ioc.mpr hδ)).1
  have ha := zero_of_small_bound hδ (fun V hv => (hp V hv).2.bands.ta)
  have hd := zero_of_small_bound hδ (fun V hv => (hp V hv).2.bands.td)
  have hk := zero_of_small_bound hδ (fun V hv => (hp V hv).2.bands.tk)
  have hT : H ∈ Icc 0 H := right_mem_Icc.mpr hH
  have hb : TrialBand.BandBounds a d k 0 :=
    ⟨ha,hd,hk,a.cross_bound d (fun h => by cases h) hT ha hd,
      a.cross_bound k (fun h => by cases h) hT ha hk,
      k.cross_bound d (fun h => by cases h) hT hk hd,
      a.transverse_of_total hH ha,d.transverse_of_total hH hd,k.transverse_of_total hH hk⟩
  have fa := fun l => input_factors a d k (fun h => by cases h) (fun h => by cases h)
    hh hB hd hk (ht.debitBalance hH l)
  have fd := fun i => input_factors d a k (fun h => by cases h) (fun h => by cases h)
    hh hB ha hk (ht.creditBalance hH i)
  refine ⟨ht,?_,hb,?_,?_,?_⟩
  · intro t ht'
    have h₁ := (a.total_mono ht' hT ht'.2).trans ha
    have h₂ := (d.total_mono ht' hT ht'.2).trans hd
    have h₃ := (k.total_mono ht' hT ht'.2).trans hk
    linarith only [h₁,h₂,h₃]
  · intro l s t h₁ h₂ h₃
    have hx := fa l s t h₁ h₂ h₃
    exact ⟨hx.1 rfl,fun hn => (hx.2 (debit_zero P H l hn)).1⟩
  · intro i s t h₁ h₂ h₃
    have hx := fd i s t h₁ h₂ h₃
    exact ⟨fun hn => hx.1 (credit_zero P H i hn),(hx.2 rfl).1⟩
  · intro i s t h₁ h₂ h₃
    exact ((fd i s t h₁ h₂ h₃).2 rfl).2

end Glass
