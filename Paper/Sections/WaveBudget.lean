import Paper.Sections.WaveCost
import Paper.Sections.WaveSumBudget

/-! §9.3. The time integral of the sum over the complete a family. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H t w γ b c : ℝ} {L N n : ℕ} {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {κ ν : Type} [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}

theorem wave_budget (hg : 1 < γ) (hH : 0 ≤ H) (hc : IsCutProfile H₀) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {φ : ℝ → ℝ} {S : Finset κ},
      F.Valid γ (reference γ) c b → IsLeafKernel φ →
      (∀ i, F.a.φ i = leafShape φ ((meshWidth 0 N)^5)) →
      meshWidth 0 N ∈ Ioc (0:ℝ) (1/16) → SharedSpeed F.a H₀ (meshWidth 0 N) →
      MeshGaps F H₀ S → WaveMotion γ F H₀ → MeshGenerators γ F H₀ S →
      (∀ t ∈ Icc 0 H, (∀ l, 0 ≤ F.v t (la l)) ∧ ∀ i, F.v t (ld i) ≤ 0) →
      let w := meshWidth 0 N
      let V := bandsMass F.a F.d F.k 0
      ∃ E : ℝ → ℝ, IntegrableOn E (Icc 0 H) ∧
        (∫ t in (0:ℝ)..H, E t) ≤ K * (w*V + w*V^2 + √w*V^3) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ ψ : Test, UnitTest 1 H ψ →
          ‖∑ i, ∫ x in Ioo (0:ℝ) 1, waveFlux γ F t ψ i x‖ ≤ E t := by
  obtain ⟨α,C,hα,hC,hf⟩ := wave_cost hg hH
  obtain ⟨β,K,hβ,hK,hg'⟩ := wave_sum_budget hg hH hc hC
  refine ⟨min α β,K,lt_min hα hβ,hK,?_⟩
  intro b hb c hc' κ ν _ _ L N n F φ S hv hφ hl hw hs hgap hm hgen hsign w V
  obtain ⟨ha,hd⟩ := le_min_iff.mp hb.2
  have he := hf b ⟨hb.1,ha⟩ c hc' hv hc hφ hl hw hs hgap hm hsign
  obtain ⟨hi,hbnd⟩ := hg' b ⟨hb.1,hd⟩ c hc' hv hw hs
  refine ⟨waveSumCost γ F H₀ C,by rwa [integrableOn_Icc_iff_integrableOn_Ioo],?_,?_⟩
  · rw [intervalIntegral.integral_of_le hH,integral_Ioc_eq_integral_Ioo]
    exact hbnd
  filter_upwards [ae_restrict_mem measurableSet_Icc,he] with t ht h
  intro ψ hψ
  exact wave_sum hc hw.1 ht hC.le hgen (fun i =>
    ∫ x in Ioo (0:ℝ) 1, waveFlux γ F t ψ i x) (h ψ hψ)

end Glass
