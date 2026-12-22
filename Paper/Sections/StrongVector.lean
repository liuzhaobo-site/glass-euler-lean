import Paper.Sections.StrongFixed

/-! §9.3. Vector-valued tests, each component in the scalar unit ball. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H t w γ b c : ℝ} {L N n : ℕ} {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {κ ν : Type} [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}

theorem vector_pairing {D B : ℝ} {f : Fin 3 → Test → ℝ}
    (hd : 0 ≤ D) (h : ∀ i ψ, UnitTest 1 H ψ → D + |f i ψ| ≤ B)
    (ψ : Fin 3 → Test) (hu : ∀ i, UnitTest 1 H (ψ i)) :
    D + |∑ i, f i (ψ i)| ≤ 3*B := by
  have hh := Finset.abs_sum_le_sum_abs (fun i => f i (ψ i)) Finset.univ
  refine (add_le_add (le_refl D) hh).trans ?_
  rw [Fin.sum_univ_three]
  linarith only [hd,h 0 _ (hu 0),h 1 _ (hu 1),h 2 _ (hu 2)]

theorem strong_vector (hg : 1 < γ) (hH : 512 ≤ H) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) :
    ∃ ε c₁ K : ℝ, 0 < ε ∧ 0 < c₁ ∧ 0 < K ∧
    ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) c₁, ∀ n : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L : ℕ}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {F : MeshRun (Fin L) κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))},
      F.Valid γ (reference γ) c b → F.Seeded J z tag → F.update J c b = z →
      Kinematics γ H₀ φ J tag W F →
      let E := compatError (trialZ γ F.U) (runPhi F)
      IntegrableOn (Function.uncurry E) (strip 1 H) ∧
      ∀ ψ : Fin 3 → Test, (∀ j, UnitTest 1 H (ψ j)) →
        (∫ z in strip 1 H, ‖E z.1 z.2‖) +
          |∑ j, weak 1 H F.U (fun u => u j) (fun u => -(flux γ u j)) (ψ j)| ≤
          K * bandsMass F.a F.d F.k 0 * trialError c b n N := by
  obtain ⟨ε,c₁,K,hε,hc₁,hK,h⟩ := strong_fixed hg hH hc hφ
  refine ⟨ε,c₁,3*K,hε,hc₁,by positivity,?_⟩
  intro b hb c h' n
  filter_upwards [h b hb c h' n] with N hn
  intro κ ν _ _ L J tag F W z hv hs hf hk E
  obtain ⟨hi,hr⟩ := hn hv hs hf hk
  refine ⟨hi,fun ψ hψ => ?_⟩
  have hd : 0 ≤ ∫ z in strip 1 H, ‖E z.1 z.2‖ := integral_nonneg fun _ => norm_nonneg _
  exact (vector_pairing (f := fun j χ =>
    weak 1 H F.U (fun u => u j) (fun u => -(flux γ u j)) χ) hd hr ψ hψ).trans_eq (by ring)

end Glass
