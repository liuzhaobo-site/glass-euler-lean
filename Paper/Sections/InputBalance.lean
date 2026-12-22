import Paper.Sections.AcousticShare
import Paper.Sections.SolvedCost

/-! §8.2. Signed balances for acoustic input labels. Birth and charge
terms may be present at different labels, never as input multipliers. -/
noncomputable section
open Set Real MeasureTheory Filter
namespace Glass
variable {ν ι κ : Type} [Fintype ι] [Fintype κ] {i j j₂ : SpeedBand}
    {H V h B : ℝ} (U : TrialBand ν i H) (F : TrialBand ι j H) (G : TrialBand κ j₂ H)

/-- The label l has balance M and input terms u, plus a new birth b
and a compensating debit c. When b vanishes the label is principal.
For ordinary labels c vanishes. -/
structure InputBalance (h B : ℝ) (l : ν) (M b c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval M 0 H
  init : 0 ≤ M 0
  mass : ∀ t ∈ Icc 0 H, U.m l t = max (M t) 0
  birth : IntegrableOn b (Icc 0 H)
  positive : ∀ᵐ t ∂volume.restrict (Icc 0 H), 0 ≤ b t ∧ 0 ≤ c t
  meas : AEStronglyMeasurable (fun t => ∫ x, u t x) (volume.restrict (Icc 0 H))
  split : LeafShares F G h B M (U.X l) (U.φ l) u
  law : ∀ᵐ t ∂volume.restrict (Icc 0 H), deriv M t = (∫ x, u t x) + b t - c t

def InputFactors (h B V : ℝ) (l : ν) (M b c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  let C := 8*(2*B/h)*V
  let a := leafCoefficient M (fun s => ∫ x, u s x)
  ∀ s t, 0 ≤ s → s ≤ t → t ≤ H →
    (b = 0 → U.m l t ≤ exp C * U.m l s) ∧
    (c = 0 → exp (-C) * U.m l s ≤ U.m l t ∧
      U.m l t = exp (∫ y in s..t, a y) * U.m l s +
        (∫ x in s..t, exp (∫ y in x..t, a y) * b x) ∧
      ∀ x ∈ Icc s t, exp (∫ y in x..t, a y) ∈ Icc (exp (-C)) (exp C))

theorem input_factors (hij : i ≠ j) (hik : i ≠ j₂)
    (hh : 0 < h) (hB : 0 ≤ B) (hf : F.total H ≤ 2*V) (hg : G.total H ≤ 2*V)
    {l : ν} {M b c : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hm : InputBalance U F G h B l M b c u) :
    InputFactors U h B V l M b c u := by
  unfold InputFactors
  intro C a s t hs hst ht
  have hH := hs.trans (hst.trans ht)
  have hc := hm.ac.continuousOn
  rw [uIcc_of_le hH] at hc
  have ha (r w : ℝ) (hr : 0 ≤ r) (hw : w ≤ H) (hrw : r ≤ w) :
      AbsolutelyContinuousOnInterval M r w :=
    hm.ac.mono (by rw [uIcc_of_le hH,uIcc_of_le hrw]; exact Icc_subset_Icc hr hw)
  have hk : 0 ≤ 2*B/h := by positivity
  have hd := LeafShares.bound F G hh hB (U.nonneg l) hm.split
  have hp := leaf_factors F G hij hik hH hk (U.lip l) (U.speed l) (U.shape l) (U.compact l)
    (U.nonneg l) (U.prob l) hf hg hc hm.meas hd hs hst ht (ha s t hs ht hst)
  have hx := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs ht)
    (hm.positive.and hm.law)
  rw [hm.mass t ⟨hs.trans hst,ht⟩,hm.mass s ⟨hs,hst.trans ht⟩]
  constructor
  · rintro rfl
    apply hp.1
    filter_upwards [hx] with x hu
    rw [hu.2,Pi.zero_apply,add_zero]
    exact sub_le_self _ hu.1.2
  rintro rfl
  have hlo : ∀ᵐ x ∂volume.restrict (Icc 0 H), (∫ y, u x y) ≤ deriv M x := by
    filter_upwards [hm.law,hm.positive] with x hu hn
    rw [hu,Pi.zero_apply,sub_zero]
    exact le_add_of_nonneg_right hn.1
  have hn (x : ℝ) (hx : x ∈ Icc 0 H) : 0 ≤ M x := by
    obtain ⟨hr,he⟩ := leaf_time_rate F G hij hik hH hk (U.lip l) (U.speed l) (U.shape l)
      (U.compact l) (U.nonneg l) (U.prob l) hf hg hc hm.meas hd
    refine balance_nonneg hx.1 (ha 0 x le_rfl hx.2 hx.1)
      (rate_on_subinterval le_rfl hx.1 hx.2 hr).1 hm.init ?_
    apply ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hx.2)
    filter_upwards [he,hlo] with y hy hly using hy.symm.trans_le hly
  refine ⟨hp.2.1 (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs ht) hlo),?_⟩
  have h₀ := hn s ⟨hs,hst.trans ht⟩
  rw [max_eq_left h₀,max_eq_left (hn t ⟨hs.trans hst,ht⟩)]
  refine hp.2.2 b h₀ ((intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
    (hm.birth.mono_set (Icc_subset_Icc hs ht))) (hx.mono fun _ h => h.1.1) ?_
  filter_upwards [hx] with y hy
  rw [hy.2,Pi.zero_apply,sub_zero]

end Glass
