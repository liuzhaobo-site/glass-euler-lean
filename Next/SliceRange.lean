import Next.SliceControl

/-! §8.4. A neighbourhood with uniform reconstruction and stability estimates. -/
noncomputable section
open Set Metric Real MeasureTheory
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {γ : ℝ}

structure SliceRange (γ : ℝ) (p : Glass.State) (r δ C : ℝ) : Prop where
  radius : 0 < r
  mass : 0 < δ
  small : δ ≤ 1
  bound : 0 < C
  estimates : ∀ {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    {H₀ φ : ℝ → ℝ} {w : ℝ}, IsCutProfile H₀ → IsLeafKernel φ → 0 < w →
    ∀ (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (t : ℝ) (v : SliceState L κ ν)
      (B : ℝ), positiveTotal v.2.1 ≤ B → B ≤ δ → v.2.2 ∈ closedBall (stateMatrix γ p) r →
      let R := sliceR γ H₀ φ w Z Y S t v
      Continuous R ∧ Integrable R ∧ (∫ x, ‖R x‖) ≤ 1/2 ∧
      Reconstructed γ R (toTri v.2.2) (C * B) (sliceProfile γ H₀ φ w Z Y S t v)

theorem slice_range (hg : 1 < γ) (p : Glass.State) : ∃ r δ C, SliceRange γ p r δ C := by
  obtain ⟨r,δ,C,hr,hδ,hC,h⟩ := slice_reconstruction hg p
  obtain ⟨ε,hε,he⟩ := sliceR_small hg
  refine ⟨r,min 1 (min δ ε),C,hr,by positivity,min_le_left _ _,hC,?_⟩
  intro L κ ν _ _ H₀ φ w hc hφ hw Z Y S t v B hv hB hm
  obtain ⟨hb,hb'⟩ := le_min_iff.mp (le_min_iff.mp hB).2
  obtain ⟨h₁,h₂,h₃⟩ := he hc hφ hw Z Y S t v (hv.trans hb')
  have hpos : 0 ≤ positiveTotal v.2.1 := Finset.sum_nonneg fun _ _ => le_max_right _ _
  obtain ⟨u,hu⟩ := h hc hφ hw Z Y S t v B (by linarith) hb hm
  refine ⟨h₁,h₂,h₃,?_⟩
  unfold sliceProfile
  rw [Reconstructed_eq_spatialProfile hg hu]
  exact hu

end Glass.LeafTable

