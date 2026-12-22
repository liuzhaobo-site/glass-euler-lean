import Next.LoadContinuous
import Next.PointDensity
import Next.SlicePhiLip
import Next.MixRegular

/-! §§7.3, 8.4. The loads at one point of space are uniformly bounded
and Lipschitz on the reconstruction region, at fixed mesh size. -/
noncomputable section
open Set Metric
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {γ r δ C K D w : ℝ} {H₀ φ : ℝ → ℝ}
    {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]

theorem SpeedRange.load_inputs (h : SpeedRange γ r δ C K D)
    (L : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν] (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ)
      (a : ℝ) (P : CutPattern L) (t : ℝ) (v : SliceState L κ ν),
      positiveTotal v.2.1 ≤ δ → v.2.2 ∈ closedBall (stateMatrix γ (reference γ)) r →
      ∀ x, |stateMatrix γ (sliceProfile γ H₀ φ w Z Y S t v x) 0 0| ≤ B ∧
      (∀ i, |sliceQ φ w Y v i x| ≤ B) ∧
      (∀ i, |sliceVelocity γ H₀ φ w Z Y S τ a P t v i| ≤ B) ∧
      ∀ i, ‖sliceField γ H₀ w Z S t v i‖ ≤ B := by
  obtain ⟨A,hA,ha⟩ := sliceQ_point (L := L) (κ := κ) (ν := ν) hφ hw
  obtain ⟨F,hF,hf⟩ := label_bounds hg
  let G := stateMatrix γ (reference γ)
  let B := max (max A F) (max (3/2) (C*δ+r+‖G‖))
  refine ⟨B,hA.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro Z Y S τ a P t v hv hm x
  have hv' := hv.trans h.small
  refine ⟨?_,fun i => (ha Y v hv' i x).1.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun i => (h.velocity_bound hg hc hφ hw Z Y S τ a P t v hv hm i).trans
      ((le_max_left _ _).trans (le_max_right _ _)),
    fun i => (hf _ (sliceField_label (w := w) hc Z S t hv' i)).1.trans
      ((le_max_right _ _).trans (le_max_left _ _))⟩
  refine (gasMatrix_entry_le _ 0 0).trans ?_
  exact (norm_le_norm_sub_add _ G).trans
    ((add_le_add_left (h.matrix_near hc hφ hw Z Y S t v hv le_rfl hm x) _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))

theorem SpeedRange.load_regular (h : SpeedRange γ r δ C K D)
    (L : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν] (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w) :
    ∃ B J : ℝ, 0 ≤ B ∧ 0 ≤ J ∧
      ∀ (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ)
      (a : ℝ) (P : CutPattern L) (t : ℝ) (v : SliceState L κ ν),
      positiveTotal v.2.1 ≤ δ → v.2.2 ∈ closedBall (stateMatrix γ (reference γ)) r →
      ∀ x i j, ‖sliceLoad γ H₀ φ w Z Y S τ a P t v x i j‖ ≤ B ∧
      ∀ v' : SliceState L κ ν, positiveTotal v'.2.1 ≤ δ →
      v'.2.2 ∈ closedBall (stateMatrix γ (reference γ)) r →
      ‖sliceLoad γ H₀ φ w Z Y S τ a P t v x i j -
        sliceLoad γ H₀ φ w Z Y S τ a P t v' x i j‖ ≤ J * dist v v' := by
  obtain ⟨B,hB,hb⟩ := h.load_inputs L κ ν hg hc hφ hw
  obtain ⟨T,hT,ht⟩ := mixB_lip (ι := Labels (Fin L) κ ν) hB
  obtain ⟨Q,hQ,hq⟩ := sliceQ_point (L := L) (κ := κ) (ν := ν) hφ hw
  obtain ⟨A,hA,ha⟩ := h.matrix_lip L κ ν hg hc hφ hw h.mass.le le_rfl
  obtain ⟨E,hE,he⟩ := h.velocity_lip L κ ν hg hc hφ hw
  obtain ⟨F,hF,hf⟩ := sliceField_lip L κ ν hg hc
  let J := A + Q + E + F
  have hj : 0 ≤ J := by unfold J; positivity
  refine ⟨4*B^6,T*J,by positivity,mul_nonneg hT.le hj,?_⟩
  intro Z Y S τ a P t v hv hm x i j
  obtain ⟨hw₁,hq₁,hv₁,hr₁⟩ := hb Z Y S τ a P t v hv hm x
  refine ⟨mixB_bound hB _ _ _ _ hw₁ hq₁ hv₁ hr₁ i j,?_⟩
  intro u hu hn
  obtain ⟨hw₂,hq₂,hv₂,hr₂⟩ := hb Z Y S τ a P t u hu hn x
  rw [mul_assoc]
  refine ht _ _ _ _ _ _ _ _ hw₁ hw₂ hq₁ hq₂ hv₁ hv₂ hr₁ hr₂ _ (mul_nonneg hj dist_nonneg)
    ?_ ?_ ?_ ?_ i j
  · refine (gasMatrix_entry_le (_ - _) 0 0).trans ?_
    exact (ha Y S Z t v u hv hu hm hn x).trans
      (mul_le_mul_of_nonneg_right (by unfold J; linarith) dist_nonneg)
  · exact fun i => ((hq Y v (hv.trans h.small) i x).2 u).trans
      (mul_le_mul_of_nonneg_right (by unfold J; linarith) dist_nonneg)
  · exact fun i => (he Z Y S τ a P t v u hv hu hm hn i).trans
      (mul_le_mul_of_nonneg_right (by unfold J; linarith) dist_nonneg)
  · exact fun i => (hf w Z S t v u i (hv.trans h.small) (hu.trans h.small)).trans
      (mul_le_mul_of_nonneg_right (by unfold J; linarith) dist_nonneg)

end Glass.LeafTable
