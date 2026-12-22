import Paper.Sections.TransportSumIntegrable

/-! §9.3. Integrate the combined signed transport estimate by Fubini. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ}

theorem transport_sum (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ Ioc (0:ℝ) δ, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {ι κ ν α : Type} [Fintype ι] [Fintype κ] [Fintype ν]
      {n : ℕ} {F : TrialRun ι κ ν α n H}, F.Valid γ (reference γ) c b →
      F.Observables γ → ∀ (S : Finset κ) (E : ℝ → ℝ), IntegrableOn E (Icc 0 H) →
      (∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ ψ : Test, UnitTest 1 H ψ →
        ‖∑ l, ∫ x in Ioo (0:ℝ) 1, (F.a.labelDensity t x l * ψ (t,x)) •
          frozenTerm γ (trialZ γ F.U t x) (F.R t (la l)) (F.v t (la l))‖ +
        ‖∑ j ∈ S, ∫ x in Ioo (0:ℝ) 1, (F.d.labelDensity t x j * ψ (t,x)) •
          frozenTerm γ (trialZ γ F.U t x) (F.R t (ld j)) (F.v t (ld j))‖ +
        ‖∫ x in Ioo (0:ℝ) 1, ∑ j ∈ Sᶜ, (F.d.labelDensity t x j * ψ (t,x)) •
          frozenTerm γ (trialZ γ F.U t x) (F.R t (ld j)) (F.v t (ld j))‖ ≤ E t) →
      ∀ i : Fin 3, ∀ ψ : Test, UnitTest 1 H ψ →
        |∫ z in strip 1 H, trialTransport γ F.U (bandsQ F.a F.d F.k) F.v F.R z i * ψ z| ≤
          ∫ t in (0:ℝ)..H, E t := by
  obtain ⟨δ,hδ,hi⟩ := transport_sum_integrable hg hH
  refine ⟨δ,hδ,?_⟩
  intro b hb c hc ι κ ν α _ _ _ n F hv ho S E he hcost i ψ hψ
  let L : State →L[ℝ] ℝ := EuclideanSpace.proj i
  have hT : IntegrableOn (fun z => trialTransport γ F.U (bandsQ F.a F.d F.k) F.v F.R z i)
      (strip 1 H) := L.integrable_comp (hi b hb c hc hv ho).integrable
  have hx := strip_mul_continuous hT hψ.1.1.continuous
  have hμ : volume.restrict (strip 1 H) =
      (volume.restrict (Icc (0:ℝ) H)).prod (volume.restrict (Ioo (0:ℝ) 1)) := by
    rw [Measure.volume_eq_prod,strip,← Measure.prod_restrict,restrict_Ioo_eq_restrict_Icc]
  rw [IntegrableOn,hμ] at hx
  rw [hμ,integral_prod _ hx,intervalIntegral.integral_of_le hH,
    ← integral_Icc_eq_integral_Ioc,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le he.integrable
  filter_upwards [ae_restrict_mem measurableSet_Icc,hcost] with t ht h
  rw [Real.norm_eq_abs]
  exact (transport_sum_slice hg hv.motion ht S i hψ).trans (h ψ hψ)

end Glass
