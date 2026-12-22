import Paper.Sections.InsideProducts

/-! §9.1. Integrated stationary births for a first-entry region. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace Glass
variable {H : ℝ} {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    {a : TrialBand (Fin L) .a H} {d : TrialBand κ .d H}
    {P : ℝ → ℝ → CrossingBook (Fin L) κ ν}
    {p : ℝ → Fin L → Fin L → ℝ} {inside : Fin L → ℝ → Prop}

theorem restricted_birth {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (T : Finset (Fin L))
    (hi : ∀ r, Integrable (fun z : ℝ × ℝ => insideSource P p inside r z.1 z.2)
      ((volume.restrict (Icc 0 H)).prod volume))
    (hu : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l, Entered p inside l t → ∀ i,
      (P t x).yad l i ≤ A*(a.labelDensity t x l*d.labelDensity t x i) +
      B*((if l ∈ T then a.labelDensity t x l else 0)*d.labelDensity t x i)) :
    (∑ r, insideBirth P p inside H r) ≤ A*a.cross d H + B*(a.subBand T).cross d H := by
  let u := a.subBand T
  have h₁ := a.band_product_integrable d
  have h₂ := u.band_product_integrable d
  have h₃ := integrable_finsetSum Finset.univ fun r _ => hi r
  have hb := (h₁.const_mul A).add (h₂.const_mul B)
  have hh := integral_mono_ae h₃.integral_prod_left hb.integral_prod_left (by
    filter_upwards [hu,ae_restrict_mem measurableSet_Icc,h₃.prod_right_ae,hb.prod_right_ae]
      with t ht hmem ht₁ ht₂
    apply integral_mono_ae ht₁ ht₂
    filter_upwards [ht] with x hx
    rw [insideSource_sum]
    exact restricted_rows a d T hA hB hmem (P t x).yad (fun l => Entered p inside l t) hx)
  rw [insideBirth_sum]
  · simp only [insideSource_sum] at hh
    refine hh.trans_eq ?_
    rw [← integral_prod _ hb,integral_add' (h₁.const_mul A) (h₂.const_mul B),
      integral_const_mul,integral_const_mul,integral_prod _ h₁,integral_prod _ h₂]
    rfl
  · exact hi

end Glass
