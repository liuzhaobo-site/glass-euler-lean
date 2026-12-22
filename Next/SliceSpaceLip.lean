import Next.SliceRange
import Mathlib.Analysis.Calculus.MeanValue

/-! §§7.2, 8.4. At fixed width the reconstructed matrix is globally
Lipschitz in the spatial point, uniformly in the admissible states. -/
noncomputable section
open Set Metric
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {γ w : ℝ} {H₀ φ : ℝ → ℝ}

/-- The two possible widths suffice for a bound independent of the number
of centres. Retain the factor of the actual positive mass. -/
theorem sliceR_space_bound (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) (hw : 0 < w) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
      (Y : ν → ℝ) (S : Finset κ) (Z : Fin L → ℝ) (t : ℝ) (v : SliceState L κ ν),
      positiveTotal v.2.1 ≤ 1 → ∀ x,
      ‖sliceR γ H₀ φ w Z Y S t v x‖ ≤ positiveTotal v.2.1 * D := by
  obtain ⟨A,hA⟩ := (leafShape_compact hφ (pow_pos hw 5)).exists_bound_of_continuous
    (leafShape_smooth hφ _).continuous
  obtain ⟨B,hB⟩ := (leafShape_compact hφ (mul_pos two_pos hw)).exists_bound_of_continuous
    (leafShape_smooth hφ _).continuous
  obtain ⟨K,hK,hb⟩ := label_bounds hg
  have hn : 0 ≤ max A B := ((norm_nonneg _).trans (hA 0)).trans (le_max_left _ _)
  refine ⟨max A B * K,mul_nonneg hn hK.le,?_⟩
  intro L κ ν _ _ Y S Z t v hv x
  have hs (i : Labels (Fin L) κ ν) (y : ℝ) : ‖leafShape φ (widthAt w i) y‖ ≤ max A B := by
    rcases i with j|r
    · exact (hA y).trans (le_max_left _ _)
    · exact (hB y).trans (le_max_right _ _)
  unfold sliceR mixR positiveTotal
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  change ‖sliceQ φ w Y v i x • sliceField γ H₀ w Z S t v i‖ ≤
    max (v.2.1 i) 0 * (max A B * K)
  rw [norm_smul,sliceQ,norm_mul,Real.norm_of_nonneg (le_max_right (v.2.1 i) 0),← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hs i _) (le_max_right _ _))
    (hb _ (sliceField_label (w := w) hc Z S t hv i)).1 (norm_nonneg _)
    (mul_nonneg (le_max_right _ _) hn)

variable {p : Glass.State} {r δ C : ℝ}

theorem SliceRange.matrix_space_lip (h : SliceRange γ p r δ C)
    (L : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν] (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y : ν → ℝ) (S : Finset κ) (Z : Fin L → ℝ)
      (t : ℝ) (v : SliceState L κ ν),
      positiveTotal v.2.1 ≤ δ → v.2.2 ∈ closedBall (stateMatrix γ p) r →
      ∀ x y, ‖stateMatrix γ (sliceProfile γ H₀ φ w Z Y S t v x) -
        stateMatrix γ (sliceProfile γ H₀ φ w Z Y S t v y)‖ ≤ K * dist x y := by
  obtain ⟨D,hD,hd⟩ := sliceR_space_bound hg hc hφ hw
  have hr := h.radius
  have hδ := h.mass
  have hC := h.bound
  refine ⟨(C * δ + (r + ‖stateMatrix γ p‖)) * (δ * D),by positivity,?_⟩
  intro Y S Z t v hv hm x y
  let f := stateMatrix γ ∘ sliceProfile γ H₀ φ w Z Y S t v
  obtain ⟨_,_,_,hu⟩ := h.estimates hc hφ hw Z Y S t v δ hv le_rfl hm
  have ha : ‖toTri v.2.2‖ ≤ r + ‖stateMatrix γ p‖ := by
    refine (norm_le_norm_sub_add _ (stateMatrix γ p)).trans (add_le_add ?_ le_rfl)
    have he := toTri_norm_sub_le v.2.2 (stateMatrix γ p)
    rw [toTri_stateMatrix,← dist_eq_norm v.2.2] at he
    exact he.trans (mem_closedBall.mp hm)
  rw [dist_eq_norm]
  refine convex_univ.norm_image_sub_le_of_norm_deriv_le (f := f)
    (fun z _ => (hu.slice.1 z).differentiableAt) ?_ (mem_univ y) (mem_univ x)
  intro z _
  rw [(hu.slice.1 z).deriv]
  have hf : ‖f z‖ ≤ C * δ + (r + ‖stateMatrix γ p‖) :=
    (norm_le_norm_sub_add _ (toTri v.2.2)).trans (add_le_add (hu.bound z) ha)
  have hR := (hd Y S Z t v (hv.trans h.small) z).trans (mul_le_mul_of_nonneg_right hv hD)
  exact (norm_mul_le _ _).trans (mul_le_mul hf hR (norm_nonneg _) (by positivity))

end Glass.LeafTable
