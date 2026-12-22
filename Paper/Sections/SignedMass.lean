import Paper.Sections.InputBalance

/-! Signed time primitive of the actual allocation. The derivative
is taken before truncation. -/
noncomputable section
open MeasureTheory Set Filter
namespace Glass.TrialBand
variable {ι : Type} {i : SpeedBand} {H : ℝ} (F : TrialBand ι i H)

def signedMass (r : ι → ℝ → ℝ) (l : ι) (t : ℝ) :=
  F.m l 0 + ∫ s in (0:ℝ)..t, r l s

theorem signed_balance {r : ι → ℝ → ℝ} (hr : F.Balances r) (hH : 0 ≤ H) (l : ι) :
    AbsolutelyContinuousOnInterval (F.signedMass r l) 0 H ∧
    0 ≤ F.signedMass r l 0 ∧
    (∀ t ∈ Icc 0 H, F.m l t = max (F.signedMass r l t) 0) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 H), deriv (F.signedMass r l) t = r l t := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hH).mpr (hr.1 l)
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => F.m l 0) 0 H :=
    (show ContDiffOn ℝ 1 (fun _ : ℝ => F.m l 0) (uIcc 0 H) from contDiffOn_const).absolutelyContinuousOnInterval
  refine ⟨hc.add (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc),?_,?_,?_⟩
  · simpa [signedMass] using F.pos l 0 (left_mem_Icc.mpr hH)
  · intro t ht
    rw [hr.2 l t ht,signedMass,intervalIntegral.integral_of_le ht.1,integral_Icc_eq_integral_Ioc]
  filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Icc] with t hd ht
  have ht' : t ∈ uIcc 0 H := by rwa [uIcc_of_le hH]
  exact ((hd ht' 0 left_mem_uIcc).const_add (F.m l 0)).deriv

end Glass.TrialBand
