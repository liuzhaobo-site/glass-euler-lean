import Next.GasRange
import Next.SliceSpaceLip

/-! §8.4. Estimates for a reconstructed physical state at moving points. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Matrix.Norms.Operator NNReal Classical Topology
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {γ w : ℝ} {φ H₀ : ℝ → ℝ}

variable {p : Glass.State} {r δ C B : ℝ}

variable {K : ℝ}

theorem GasRange.physical_near (h : GasRange γ p r δ C K) (hp : Physical γ p)
    {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (t : ℝ) (v : SliceState L κ ν)
    (hv : positiveTotal v.2.1 ≤ δ) (hm : v.2.2 ∈ closedBall (stateMatrix γ p) r)
    (x : ℝ) :
    let u := sliceProfile γ H₀ φ w Z Y S t v x
    Physical γ u ∧ ‖u - p‖ ≤ K * (C * δ + r) := by
  have hu := (h.estimates hc hφ hw Z Y S t v δ hv le_rfl hm).2.2.2.physical x
  have hn := h.matrix_near hc hφ hw Z Y S t v hv le_rfl hm x
  have ha := h.bound
  have hb := h.mass
  have hr := h.radius
  refine ⟨hu,(h.inverse _ _ hu hp hn ?_).trans (mul_le_mul_of_nonneg_left hn h.pos.le)⟩
  rw [sub_self,norm_zero]
  positivity

theorem GasRange.moving_lip (h : GasRange γ p r δ C K)
    (L : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν] (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w) :
    ∃ D : ℝ, 0 < D ∧ ∀ (Y : ν → ℝ) (S : Finset κ) (Z : Fin L → ℝ)
      (t : ℝ) (v v' : SliceState L κ ν),
      positiveTotal v.2.1 ≤ δ → positiveTotal v'.2.1 ≤ δ →
      v.2.2 ∈ closedBall (stateMatrix γ p) r → v'.2.2 ∈ closedBall (stateMatrix γ p) r →
      ∀ x y, ‖sliceProfile γ H₀ φ w Z Y S t v x -
        sliceProfile γ H₀ φ w Z Y S t v' y‖ ≤ D * (dist v v' + dist x y) := by
  obtain ⟨A,hA,ha⟩ := h.matrix_lip L κ ν hg hc hφ hw h.mass.le le_rfl
  obtain ⟨D,hD,hd⟩ := h.matrix_space_lip L κ ν hg hc hφ hw
  have hk := h.pos
  refine ⟨K * (A + D),by positivity,?_⟩
  intro Y S Z t v v' hv hv' hm hm' x y
  have hu := (h.estimates hc hφ hw Z Y S t v δ hv le_rfl hm).2.2.2.physical x
  have hu' := (h.estimates hc hφ hw Z Y S t v' δ hv' le_rfl hm').2.2.2.physical y
  refine (h.inverse _ _ hu hu' (h.matrix_near hc hφ hw Z Y S t v hv le_rfl hm x)
    (h.matrix_near hc hφ hw Z Y S t v' hv' le_rfl hm' y)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk.le
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (stateMatrix γ (sliceProfile γ H₀ φ w Z Y S t v' x)) _).trans
    ((add_le_add (ha Y S Z t v v' hv hv' hm hm' x) (hd Y S Z t v' hv' hm' x y)).trans ?_)
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right dist_nonneg) hA.le)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left dist_nonneg) hD)

end Glass.LeafTable

