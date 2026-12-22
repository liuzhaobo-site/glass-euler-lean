import Next.SliceChange

noncomputable section
open Set Metric MeasureTheory Filter
open scoped Matrix.Norms.Operator NNReal Classical Topology
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {γ w : ℝ} {φ H₀ : ℝ → ℝ}

theorem sliceR_lip (L : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν] (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y : ν → ℝ) (S : Finset κ) (Z : Fin L → ℝ)
      (t : ℝ) (v v' : SliceState L κ ν),
      positiveTotal v.2.1 ≤ 1 → positiveTotal v'.2.1 ≤ 1 →
      (∫ x, ‖sliceR γ H₀ φ w Z Y S t v x - sliceR γ H₀ φ w Z Y S t v' x‖) ≤
      K * dist v v' := by
  obtain ⟨D,hD,hd⟩ := sliceR_change L κ ν hg hc hφ hw
  obtain ⟨A,hA,ha⟩ := sliceField_lip L κ ν hg hc
  refine ⟨D * (1 + A),by positivity,?_⟩
  intro Y S Z t v v' hv hv'
  refine (hd Y S Z Z t t v v' hv hv').trans ?_
  rw [mul_assoc,add_mul,one_mul]
  apply mul_le_mul_of_nonneg_left _ hD
  apply add_le_add le_rfl
  exact (dist_pi_le_iff (by positivity)).mpr (fun i => by
    rw [dist_eq_norm]
    exact ha w Z S t v v' i hv hv')

variable {p : Glass.State} {r δ C B : ℝ}

theorem SliceRange.matrix_lip (h : SliceRange γ p r δ C)
    (L : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν] (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (hB : 0 ≤ B) (hb : B ≤ δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Y : ν → ℝ) (S : Finset κ) (Z : Fin L → ℝ)
      (t : ℝ) (v v' : SliceState L κ ν),
      positiveTotal v.2.1 ≤ B → positiveTotal v'.2.1 ≤ B →
      v.2.2 ∈ closedBall (stateMatrix γ p) r → v'.2.2 ∈ closedBall (stateMatrix γ p) r →
      ∀ x, ‖stateMatrix γ (sliceProfile γ H₀ φ w Z Y S t v x) -
        stateMatrix γ (sliceProfile γ H₀ φ w Z Y S t v' x)‖ ≤ K * dist v v' := by
  obtain ⟨D,hD,hd⟩ := sliceR_lip L κ ν hg hc hφ hw
  have hr := h.radius
  have hC := h.bound
  refine ⟨2 * (1 + (C * B + (r + ‖stateMatrix γ p‖)) * D),by positivity,?_⟩
  intro Y S Z t v v' hv hv' hm hm' x
  obtain ⟨hr₁,hi,hδ,hu⟩ := h.estimates hc hφ hw Z Y S t v B hv hb hm
  obtain ⟨hr₂,hj,_,hu'⟩ := h.estimates hc hφ hw Z Y S t v' B hv' hb hm'
  refine (hu.stable hu' hr₁ hr₂ hi hj hδ x).trans ?_
  have h₁ : ‖toTri v.2.2 - toTri v'.2.2‖ ≤ dist v v' := by
    apply (toTri_norm_sub_le _ _).trans
    rw [← dist_eq_norm,Prod.dist_eq,Prod.dist_eq (x := v.2)]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have h₂ : ‖toTri v'.2.2‖ ≤ r + ‖stateMatrix γ p‖ := by
    refine (norm_le_norm_sub_add _ (stateMatrix γ p)).trans (add_le_add ?_ le_rfl)
    have he := toTri_norm_sub_le v'.2.2 (stateMatrix γ p)
    rw [toTri_stateMatrix,← dist_eq_norm v'.2.2] at he
    exact he.trans (mem_closedBall.mp hm')
  have hh := hd Y S Z t v v' (hv.trans (hb.trans h.small)) (hv'.trans (hb.trans h.small))
  conv_rhs => rw [mul_assoc,add_mul,one_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁
    (mul_le_mul (add_le_add le_rfl h₂) hh (integral_nonneg fun _ => norm_nonneg _)
      (by positivity))) (by norm_num)

end Glass.LeafTable

