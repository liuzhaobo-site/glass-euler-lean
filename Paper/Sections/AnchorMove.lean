import Paper.Sections.CompatAnchor

/-! §9.3. A translation of one matrix atom changes its cumulative
primitive on a half-open interval. Neither endpoint has to be in (0,1). -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

def anchorMove (a b : ℝ) (M : GasMatrix) (x : ℝ) : GasMatrix :=
  (if a ≤ x then M else 0) - (if b ≤ x then M else 0)

private theorem anchorMove_ordered {a b : ℝ} (hab : a ≤ b) (M : GasMatrix) :
    Integrable (anchorMove a b M) ∧ (∫ x, ‖anchorMove a b M x‖) = (b-a)*‖M‖ := by
  have he : anchorMove a b M = (Ico a b).indicator (fun _ => M) := by
    funext x
    unfold anchorMove
    rcases lt_or_ge x a with hx|hx
    · simp [hx.not_ge,(hx.trans_le hab).not_ge]
    rcases lt_or_ge x b with hy|hy
    · rw [indicator_of_mem (show x ∈ Ico a b from ⟨hx,hy⟩)]
      simp [hx,hy.not_ge]
    · simp [hx,hy,hy.not_gt]
  have hi : IntegrableOn (fun _ => M) (Ico a b) := integrableOn_const (by simp)
  rw [he]
  refine ⟨(integrable_indicator_iff measurableSet_Ico).mpr hi,?_⟩
  simp_rw [norm_indicator_eq_indicator_norm]
  rw [integral_indicator measurableSet_Ico,setIntegral_const,Real.volume_real_Ico_of_le hab,
    smul_eq_mul]

theorem anchorMove_mass (a b : ℝ) (M : GasMatrix) :
    Integrable (anchorMove a b M) ∧ (∫ x, ‖anchorMove a b M x‖) = |a-b| * ‖M‖ := by
  rcases le_total a b with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact anchorMove_ordered h M
  have he : anchorMove a b M = fun x => -anchorMove b a M x := by
    funext x
    simp [anchorMove]
  obtain ⟨hi,hm⟩ := anchorMove_ordered h M
  rw [he,abs_of_nonneg (sub_nonneg.mpr h)]
  exact ⟨hi.neg,by simpa only [norm_neg] using hm⟩

theorem anchor_move_single (a b : ℝ) (M : GasMatrix) :
    (∫ x in Ioo (0:ℝ) 1, ‖anchorMove a b M x‖) ≤ |a-b| * ‖M‖ := by
  obtain ⟨hi,hm⟩ := anchorMove_mass a b M
  exact (setIntegral_le_integral hi.norm (ae_of_all _ fun _ => norm_nonneg _)).trans_eq hm

variable {ι : Type*}

theorem anchor_move_sum (I : Finset ι) (a b : ι → ℝ) (M : ι → GasMatrix) :
    let P := fun x => ∑ i ∈ I, anchorMove (a i) (b i) (M i) x
    IntegrableOn P (Ioo 0 1) ∧
    (∫ x in Ioo (0:ℝ) 1, ‖P x‖) ≤ ∑ i ∈ I, |a i-b i| * ‖M i‖ := by
  intro P
  have hi (i) (_ : i ∈ I) := (anchorMove_mass (a i) (b i) (M i)).1.integrableOn
    (s := Ioo (0:ℝ) 1)
  have hp : IntegrableOn P (Ioo 0 1) := integrable_finsetSum _ hi
  refine ⟨hp,?_⟩
  calc
    _ ≤ ∫ x in Ioo (0:ℝ) 1, ∑ i ∈ I, ‖anchorMove (a i) (b i) (M i) x‖ := by
      exact integral_mono hp.norm (integrable_finsetSum _ fun i h => (hi i h).norm)
        (fun x => norm_sum_le _ _)
    _ ≤ _ := by
      rw [integral_finsetSum _ fun i h => (hi i h).norm]
      exact Finset.sum_le_sum fun _ _ => anchor_move_single _ _ _

theorem anchor_move {Z E : ℝ → GasMatrix} {A : GasMatrix} {B : ℝ}
    (hz : IntegrableOn Z (Ioo 0 1))
    (he : IntegrableOn (fun y => E y * Z y) (Ioo 0 1))
    (hzero : (∫ y in Ioo (0:ℝ) 1, E y * Z y) = 0)
    (ha : (∫ y in Ioo (0:ℝ) 1, Z y) = A) (hu : IsUnit A)
    (hZ : ∀ y ∈ Ioo (0:ℝ) 1, ‖Z y‖ ≤ B) (hA : ‖A⁻¹‖ ≤ B)
    (hi : IntegrableOn E (Ioo 0 1)) (I : Finset ι) (a b : ι → ℝ) (M : ι → GasMatrix)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, E x - E y =
      (∑ i ∈ I, anchorMove (a i) (b i) (M i) x) -
      (∑ i ∈ I, anchorMove (a i) (b i) (M i) y)) :
    (∫ x in Ioo (0:ℝ) 1, ‖E x‖) ≤ 2*B^2 * ∑ i ∈ I, |a i-b i| * ‖M i‖ := by
  obtain ⟨hp,hm⟩ := anchor_move_sum I a b M
  exact (compat_anchor_l1 hz he hzero ha hu hZ hA hi hp hd).trans
    (mul_le_mul_of_nonneg_left hm (by positivity))

end Glass
