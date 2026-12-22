import Paper.Sections.GridMotion

/-! §9.3, equation (9.5) on the prescribed launch grid. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H t w γ b c : ℝ} {L N n : ℕ} {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {κ ν : Type} [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}

theorem strong_grid (hg : 1 < γ) (hH : 512 ≤ H) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) :
    ∃ ε c₁ K : ℝ, 0 < ε ∧ 0 < c₁ ∧ 0 < K ∧
    ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) c₁, ∀ n : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L : ℕ}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {F : MeshRun (Fin L) κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))},
      F.Valid γ (reference γ) c b → F.Seeded J z tag → F.update J c b = z →
      GridMotion γ H₀ φ J tag W F →
      let E := compatError (trialZ γ F.U) (runPhi F)
      IntegrableOn (Function.uncurry E) (strip 1 H) ∧
      ∀ ψ : Fin 3 → Test, (∀ j, UnitTest 1 H (ψ j)) →
        (∫ z in strip 1 H, ‖E z.1 z.2‖) +
          |∑ j, weak 1 H F.U (fun u => u j) (fun u => -(flux γ u j)) (ψ j)| ≤
          K * bandsMass F.a F.d F.k 0 * trialError c b n N := by
  obtain ⟨ε,c₁,K,hε,hc₁,hK,h⟩ := strong_vector hg hH hc hφ
  obtain ⟨α,hα,hs⟩ := grid_kinematics (φ := φ) hg (by linarith : 0 ≤ H) hc
  refine ⟨min ε α,min c₁ 1,K,lt_min hε hα,lt_min hc₁ zero_lt_one,hK,?_⟩
  intro b hb c hc' n
  obtain ⟨hb₁,hb₂⟩ := le_min_iff.mp hb.2
  obtain ⟨hc₁',hc₂⟩ := le_min_iff.mp hc'.2
  filter_upwards [h b ⟨hb.1,hb₁⟩ c ⟨hc'.1,hc₁'⟩ n,
    hs b ⟨hb.1,hb₂⟩ c ⟨hc'.1,hc₂⟩ n] with N h₁ h₂
  intro κ ν _ _ L J tag F W z hv hseed hf hm
  exact h₁ hv hseed hf (h₂ hv hseed hm)

end Glass
