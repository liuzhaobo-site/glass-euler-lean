import Paper.Sections.BaseVariation
import Paper.Sections.FirstPass

/-! §9.3. An absolute L¹ bound uniform in the label count and the mesh. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]


theorem conjugate_variation {Z D : ℝ → GasMatrix} {B K : ℝ} (hc : Continuous Z)
    (hz : ∀ x, IsUnit (Z x)) (hz₁ : ∀ x, ‖Z x‖ ≤ B) (hz₂ : ∀ x, ‖(Z x)⁻¹‖ ≤ B)
    (hD : Integrable D) (hd : (∫ x, ‖D x‖) ≤ K) :
    Integrable (fun x => Z x * D x * (Z x)⁻¹) ∧
    (∫ x, ‖Z x * D x * (Z x)⁻¹‖) ≤ B^2*K := by
  have h (x : ℝ) : ‖Z x * D x * (Z x)⁻¹‖ ≤ B^2 * ‖D x‖ := by
    have hb := (norm_nonneg _).trans (hz₁ x)
    rw [sq, mul_right_comm B B]
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hz₁ x) (norm_nonneg _)))
      (hz₂ x) (norm_nonneg _) (by positivity))
  have hc' : Continuous (fun x => (Z x)⁻¹) := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact continuous_iff_continuousAt.mpr fun x =>
      (differentiableAt_inverse (𝕜 := ℝ) (hz x)).continuousAt.comp (hc.continuousAt)
  have hI : Integrable (fun x => Z x * D x * (Z x)⁻¹) := by
    apply (hD.norm.const_mul (B ^ 2)).mono'
      ((hc.aestronglyMeasurable.mul hD.aestronglyMeasurable).mul hc'.aestronglyMeasurable)
    exact ae_of_all _ h
  refine ⟨hI,(integral_mono hI.norm (hD.norm.const_mul (B^2)) h).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)

theorem spatial_variation (hg : 1 < γ) (hH : 0 ≤ H) {H₀ : ℝ → ℝ} (hp : IsCutProfile H₀) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H},
      F.Valid γ (reference γ) c b →
      (∀ t ∈ Icc 0 H, (∀ l, 0 ≤ F.v t (la l)) ∧ ∀ i, F.v t (ld i) ≤ 0) →
      ∀ S : Finset κ, ∀ t ∈ Icc 0 H, ∀ e,
      Integrable (spatialColumn γ F H₀ S t e) ∧
      (∫ x, ‖spatialColumn γ F H₀ S t e x‖) ≤ K := by
  have hu : IsUnit (stateMatrix γ (reference γ)) := gasMatrix_isUnit _ _ _ _
  obtain ⟨r,M,hr,_,hM,hinv⟩ := uniform_inverse hu
  obtain ⟨δ,hδ,hz⟩ := trial_matrix_small hg hH (reference γ) hr
  obtain ⟨β,_,hβ,_,hs⟩ := run_system hg hH
  obtain ⟨C,hC,hbase⟩ := base_variation hg hp
  have hM' : 0 < M := one_pos.trans_le hM
  refine ⟨min β (min (δ/11) (1/22)),M^2*C,by positivity,by positivity,?_⟩
  intro b hb c hcb κ ν _ _ L N n F hv hsign S t ht e
  obtain ⟨hβ',h'⟩ := le_min_iff.mp hb.2
  obtain ⟨hδ',hη'⟩ := le_min_iff.mp h'
  have hV : 0 ≤ 11*b := mul_nonneg (by norm_num) hb.1.le
  have hsys := (hs b ⟨hb.1,hβ'⟩ c hcb hv hsign).1
  have hZ (z) := hinv _ (hz (11*b) ⟨hV,by linarith⟩ hsys t ht z)
  obtain ⟨hi,hb₀⟩ := hbase F S t ht ((hsys.mass t ht).trans (by linarith)) e
  exact conjugate_variation (Z := fun x => stateMatrix γ (F.U t x))
    (continuous_iff_continuousAt.mpr fun x => (hv.motion.spatial t ht x).continuousAt)
    (fun x => (hZ x).1) (fun x => (hZ x).2.1) (fun x => (hZ x).2.2) hi hb₀

end Glass
