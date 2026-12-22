import Next.OrdinaryLocal

/-! Simultaneous size and difference bounds for conjugated integrals. -/
noncomputable section
open Set MeasureTheory
open scoped Classical NNReal Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ r δ C w : ℝ} {φ H₀ : ℝ → ℝ} {L N : ℕ}
    {κ ν : Type} [Fintype κ] [Fintype ν]

theorem SliceRange.ordinary_size (h : SliceRange γ (reference γ) r δ C)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
      (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (t : ℝ),
      ∀ v ∈ localDomain γ r δ L κ ν, ∀ i : Labels (Fin L) κ ν, ∀ R : GasMatrix,
        ‖R‖ ≤ B →
        ‖ordinaryColumn (snapshotMatrix γ H₀ φ w Z Y S t v) (shapeAt φ w Y v i) R‖ ≤ J := by
  obtain ⟨M,_,hb⟩ := h.inverse_bound
  refine ⟨M^2*B,by positivity,?_⟩
  intro L κ ν _ _ Z Y S t v hv i R hR
  have hz := hb hc hφ hw Z Y S t v hv.1 hv.2
  obtain ⟨_,hn,_,hi,he⟩ := leafShape_translate hφ (widthAt_pos hw i) (centreAt Y v i)
  refine (norm_integral_le_integral_norm _).trans (conjugate_variation
    (h.matrix_cont hc hφ hw Z Y S t v hv.1 hv.2) (fun x => (hz x).1)
    (fun x => (hz x).2.1) (fun x => (hz x).2.2) (hi.smul_const R) ?_).2
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hn _),integral_mul_const,he,one_mul]
  exact hR

theorem SliceRange.ordinary_regular (h : SliceRange γ (reference γ) r δ C)
    (L : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν] (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ J : ℝ, 1 ≤ J ∧
    ∀ (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (t : ℝ),
      ∀ v ∈ localDomain γ r δ L κ ν, ∀ u ∈ localDomain γ r δ L κ ν,
      ∀ i : Labels (Fin L) κ ν, ∀ R T : GasMatrix, ‖R‖ ≤ B → ‖T‖ ≤ B →
        ‖R-T‖ ≤ B*dist v u →
        let A := fun a Q => ordinaryColumn (snapshotMatrix γ H₀ φ w Z Y S t a)
          (shapeAt φ w Y a i) Q
        ‖A v R‖ ≤ J ∧ ‖A u T‖ ≤ J ∧ ‖A v R - A u T‖ ≤ J * dist v u := by
  obtain ⟨M,_,hm⟩ := h.ordinary_size hc hφ hw hB
  obtain ⟨K,_,hk⟩ := h.ordinary_lip L κ ν hg hc hφ hw hB
  let J := max 1 (max M K)
  have hM : M ≤ J := (le_max_left _ _).trans (le_max_right _ _)
  have hK : K ≤ J := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨J,le_max_left _ _,?_⟩
  intro Z Y S t v hv u hu i R T hR hT h
  exact ⟨(hm Z Y S t v hv i R hR).trans hM,(hm Z Y S t u hu i T hT).trans hM,
    (hk Z Y S t v hv u hu i R T hR hT h).trans (mul_le_mul_of_nonneg_right hK dist_nonneg)⟩

end Glass.LeafTable
