import Next.SliceLip

/-! §8.4. Small neighbourhoods for the physical gas bounds. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Matrix.Norms.Operator NNReal Classical Topology
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {γ w : ℝ} {φ H₀ : ℝ → ℝ}

variable {p : Glass.State} {r δ C B : ℝ}

theorem SliceRange.restrict (h : SliceRange γ p r δ C) {r' δ' : ℝ}
    (hr : r' ∈ Ioc 0 r) (hd : δ' ∈ Ioc 0 δ) : SliceRange γ p r' δ' C := by
  refine ⟨hr.1,hd.1,hd.2.trans h.small,h.bound,?_⟩
  intro L κ ν _ _ H₀ φ w hc hφ hw Z Y S t v B hv hb hm
  exact h.estimates hc hφ hw Z Y S t v B hv (hb.trans hd.2)
    (closedBall_subset_closedBall hr.2 hm)

theorem SliceRange.matrix_near (h : SliceRange γ p r δ C)
    {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (t : ℝ) (v : SliceState L κ ν)
    (hv : positiveTotal v.2.1 ≤ B) (hb : B ≤ δ) (hm : v.2.2 ∈ closedBall (stateMatrix γ p) r)
    (x : ℝ) :
    ‖stateMatrix γ (sliceProfile γ H₀ φ w Z Y S t v x) - stateMatrix γ p‖ ≤ C * B + r := by
  have hu := (h.estimates hc hφ hw Z Y S t v B hv hb hm).2.2.2
  refine (norm_sub_le_norm_sub_add_norm_sub _ (toTri v.2.2) _).trans
    (add_le_add (hu.bound x) ?_)
  have he := toTri_norm_sub_le v.2.2 (stateMatrix γ p)
  rw [toTri_stateMatrix,← dist_eq_norm v.2.2] at he
  exact he.trans (mem_closedBall.mp hm)

structure GasRange (γ : ℝ) (p : Glass.State) (r δ C K : ℝ) : Prop
    extends SliceRange γ p r δ C where
  pos : 0 < K
  inverse : ∀ u v : Glass.State, Physical γ u → Physical γ v →
    ‖stateMatrix γ u - stateMatrix γ p‖ ≤ C * δ + r →
    ‖stateMatrix γ v - stateMatrix γ p‖ ≤ C * δ + r →
    ‖u-v‖ ≤ K * ‖stateMatrix γ u - stateMatrix γ v‖

theorem gas_range (hg : 1 < γ) (hp : Physical γ p) (ε : ℝ) (hε : 0 < ε) :
    ∃ r δ C K, GasRange γ p r δ C K ∧ K * (C * δ + r) ≤ ε ∧ δ ≤ ε := by
  obtain ⟨R,d,C,h⟩ := slice_range hg p
  obtain ⟨a,K,ha,hK,hi⟩ := state_matrix_inverse_lip hg hp
  let b := min a (ε/K)
  have hb : 0 < b := by unfold b; positivity
  let r := min R (b/2)
  let δ := min d (min ε (b/2/C))
  have hr := h.radius
  have hd := h.mass
  have hc := h.bound
  have hs : C * δ + r ≤ b := by
    have h₁ := (le_div_iff₀ hc).mp
      (show δ ≤ b/2/C from (min_le_right _ _).trans (min_le_right _ _))
    have h₂ : r ≤ b/2 := min_le_right _ _
    linarith
  have hl := h.restrict (r' := r) (δ' := δ)
    ⟨by unfold r; positivity,min_le_left _ _⟩ ⟨by unfold δ; positivity,min_le_left _ _⟩
  refine ⟨r,δ,C,K,⟨hl,hK,?_⟩,?_,(min_le_right _ _).trans (min_le_left _ _)⟩
  · have he := hs.trans (min_le_left _ _)
    exact fun u v hu hv h₁ h₂ => hi u v hu hv (h₁.trans he) (h₂.trans he)
  · rw [mul_comm]
    exact (le_div_iff₀ hK).mp (hs.trans (min_le_right _ _))

end Glass.LeafTable

