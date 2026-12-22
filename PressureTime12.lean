import PressureBV12
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Glass.New12

/-- The spatial essential log-pressure variation is integrally bounded
for all time-continuous paths with the prescribed BV budget. This uses
the upper integral, hence does not assume a choice of BV representatives
measurable in time. -/
theorem pressure_variation_time {γ : ℝ} (hg : 1 < γ) {p : State} (hp : Physical γ p) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ L T ρ : ℝ, 0 < T → 0 < ρ → ρ ≤ r →
      ∀ U : Path, Budget L T p ρ U →
        ∫⁻ t, scalarTV L (fun x => Real.log (pressure γ (U t x))) ∂dx T ≤ ENNReal.ofReal (C*ρ*T) := by
  obtain ⟨r,C,hr,hC,h⟩ := pressure_variation hg hp
  refine ⟨r,C,hr,hC,?_⟩
  intro L T ρ hT hρ hρr U hU
  have hz : ∀ᵐ t ∂dx T, scalarTV L (fun x => Real.log (pressure γ (U t x))) ≤ ENNReal.ofReal (C*ρ) := by
    unfold dx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact h L ρ hρ hρr (U t) (hU.2 t (Ioo_subset_Icc_self ht))
  refine (lintegral_mono_ae hz).trans_eq ?_
  rw [lintegral_const,dx,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,← ENNReal.ofReal_mul (by positivity : 0 ≤ C*ρ)]
end Glass.New12
