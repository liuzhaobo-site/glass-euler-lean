import Next.OrdinaryChange
import Next.InverseRegular
import Next.MatrixBounds

/-! §8.4. Compare the ordinary conjugate integrals along two states.
The transported matrix can vary with the mass of a whole group. -/
noncomputable section
open Set Metric MeasureTheory
open scoped Classical NNReal Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ r δ C w : ℝ} {φ H₀ : ℝ → ℝ} {L : ℕ}
    {κ ν : Type} [Fintype κ] [Fintype ν]

def shapeAt (φ : ℝ → ℝ) (w : ℝ) (Y : ν → ℝ) (v : SliceState L κ ν)
    (i : Labels (Fin L) κ ν) (x : ℝ) := leafShape φ (widthAt w i) (x-centreAt Y v i)

theorem shapeAt_change (L : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν]
    (hφ : IsLeafKernel φ) (hw : 0 < w) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (Y : ν → ℝ) (v u : SliceState L κ ν) (i : Labels (Fin L) κ ν),
      (∫ x, |shapeAt φ w Y v i x - shapeAt φ w Y u i x|) ≤ A*dist v u := by
  have step (i : Labels (Fin L) κ ν) :
      ∃ A : ℝ, 0 ≤ A ∧ ∀ (Y : ν → ℝ) (v u : SliceState L κ ν),
        (∫ x, |shapeAt φ w Y v i x - shapeAt φ w Y u i x|) ≤ A*dist v u := by
    have hc := leafShape_compact hφ (widthAt_pos hw i)
    obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc
      (leafShape_smooth hφ _) (by simp)
    refine ⟨2*volume.real (tsupport (leafShape φ (widthAt w i)))*K,by positivity,?_⟩
    intro Y v u
    exact (shape_translation_bound hc hK _ _).trans
      (mul_le_mul_of_nonneg_left (centreAt_dist Y v u i) (by positivity))
  choose A ha hh using step
  refine ⟨∑ i, A i,Finset.sum_nonneg fun i _ => ha i,?_⟩
  intro Y v u i
  exact (hh i Y v u).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ i)) dist_nonneg)

theorem SliceRange.matrix_cont {p : Glass.State} (h : SliceRange γ p r δ C)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (t : ℝ) (v : SliceState L κ ν)
    (hv : positiveTotal v.2.1 ≤ δ)
    (hm : v.2.2 ∈ closedBall (stateMatrix γ p) r) :
    Continuous (snapshotMatrix γ H₀ φ w Z Y S t v) := by
  have ha := (h.estimates hc hφ hw Z Y S t v δ hv le_rfl hm).2.2.2
  exact continuous_iff_continuousAt.mpr fun z => (ha.slice.1 z).continuousAt

theorem SliceRange.ordinary_lip (h : SliceRange γ (reference γ) r δ C)
    (L : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν] (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ J : ℝ, 0 ≤ J ∧
    ∀ (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (t : ℝ),
      ∀ v ∈ localDomain γ r δ L κ ν, ∀ u ∈ localDomain γ r δ L κ ν,
      ∀ i : Labels (Fin L) κ ν, ∀ R T : GasMatrix, ‖R‖ ≤ B → ‖T‖ ≤ B →
        ‖R-T‖ ≤ B*dist v u →
        ‖ordinaryColumn (snapshotMatrix γ H₀ φ w Z Y S t v) (shapeAt φ w Y v i) R -
          ordinaryColumn (snapshotMatrix γ H₀ φ w Z Y S t u) (shapeAt φ w Y u i) T‖ ≤
          J*dist v u := by
  obtain ⟨M,hM,hb⟩ := h.inverse_bound
  obtain ⟨A,hA,ha⟩ := h.matrix_lip L κ ν hg hc hφ hw h.mass.le le_rfl
  obtain ⟨Q,hQ,hq⟩ := shapeAt_change L κ ν hφ hw
  let D := max M B
  let K := max (max A (M^2*A)) (max B Q)
  have hD : 0 ≤ D := hB.trans (le_max_right _ _)
  have hK : 0 ≤ K := hA.le.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨(D^3+3*D^2)*K,by positivity,?_⟩
  intro Z Y S t v hv u hu i R T hR hT ht
  have h₁ := hb hc hφ hw Z Y S t v hv.1 hv.2
  have h₂ := hb hc hφ hw Z Y S t u hu.1 hu.2
  have hd := ha Y S Z t v u hv.1 hu.1 hv.2 hu.2
  have h₃ := leafShape_translate hφ (widthAt_pos hw i) (centreAt Y v i)
  have h₄ := leafShape_translate hφ (widthAt_pos hw i) (centreAt Y u i)
  rw [mul_assoc]
  refine ordinaryColumn_change (M := D)
    (h.matrix_cont hc hφ hw Z Y S t v hv.1 hv.2)
    (h.matrix_cont hc hφ hw Z Y S t u hu.1 hu.2)
    (fun x => (h₁ x).1) (fun x => (h₂ x).1)
    (fun x => (h₁ x).2.1.trans (le_max_left _ _))
    (fun x => (h₁ x).2.2.trans (le_max_left _ _))
    (fun x => (h₂ x).2.1.trans (le_max_left _ _))
    (fun x => (h₂ x).2.2.trans (le_max_left _ _))
    (hR.trans (le_max_right _ _)) (hT.trans (le_max_right _ _))
    h₃.2.2.2.2 h₄.2.2.2.2 h₄.2.1 ?_ ?_ ?_ ?_
  · exact fun x => (hd x).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) dist_nonneg)
  · intro x
    refine (inverse_change (h₁ x).1 (h₂ x).1 (h₁ x).2.2 (h₂ x).2.2).trans ?_
    refine (mul_le_mul_of_nonneg_left (hd x) (sq_nonneg M)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) dist_nonneg
  · exact ht.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) dist_nonneg)
  · exact (hq Y v u i).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) dist_nonneg)

end Glass.LeafTable
