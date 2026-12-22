import Paper.Sections.CutBalance

/-! §§8.3,9.3. A group average redistributes the integrated cut term.
The sum of the variations of the original and redistributed terms
costs at most twice the original bound, even for zero total mass. -/
noncomputable section
open MeasureTheory Set
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {γ H t w M C : ℝ} {L : ℕ} {H₀ : ℝ → ℝ}
    {a : TrialBand (Fin L) .a H} {U : Path} {l : Fin L}

/-- The two full-line variations, before summing over moving classes. -/
def cutVariation (γ : ℝ) (a : TrialBand (Fin L) .a H) (U : Path)
    (H₀ : ℝ → ℝ) (w t : ℝ) (l : Fin L) :=
  let Z := fun x => stateMatrix γ (U t x)
  ∫ x, ‖a.labelDensity t x l • (Z x * cutSlope γ a H₀ w t l * (Z x)⁻¹)‖

def correctionVariation (γ : ℝ) (a : TrialBand (Fin L) .a H) (U : Path)
    (H₀ : ℝ → ℝ) (w t : ℝ) (l : Fin L) :=
  ∫ x, ‖a.labelDensity t x l • groupCorrection γ a U H₀ w t l‖

theorem cut_variation_le (ht : t ∈ Icc 0 H) (hM : 0 ≤ M)
    (hz : ∀ x, ‖stateMatrix γ (U t x)‖ ≤ M)
    (hi : ∀ x, ‖(stateMatrix γ (U t x))⁻¹‖ ≤ M) :
    cutVariation γ a U H₀ w t l ≤ M^2 * (a.m l t * ‖cutSlope γ a H₀ w t l‖) := by
  let D := cutSlope γ a H₀ w t l
  let Z := fun x => stateMatrix γ (U t x)
  calc
    _ ≤ ∫ x, a.labelDensity t x l * (M^2 * ‖D‖) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _)
        ((a.label_spec ht l).2.2.mul_const _) (ae_of_all _ fun x => ?_)
      dsimp only
      rw [norm_smul,Real.norm_of_nonneg (a.density_pos ht x l)]
      apply mul_le_mul_of_nonneg_left _ (a.density_pos ht x l)
      calc
        _ ≤ ‖Z x * D‖ * ‖(Z x)⁻¹‖ := norm_mul_le _ _
        _ ≤ (M * ‖D‖) * M := mul_le_mul
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hz x) (norm_nonneg _)))
          (hi x) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    _ = _ := by rw [integral_mul_const,a.label_mass]; unfold D; ring

theorem correction_variation_le (hc : IsCutProfile H₀) (hw : 0 < w) (ht : t ∈ Icc 0 H) :
    let I := waveGroup a H₀ w t l
    (∑ i : I, correctionVariation γ a U H₀ w t i) ≤
      ∑ i : I, cutVariation γ a U H₀ w t i := by
  intro I
  let D := groupCorrection γ a U H₀ w t l
  let Z := fun x => stateMatrix γ (U t x)
  have hf (i : I) : correctionVariation γ a U H₀ w t i = a.m i t * ‖D‖ := by
    unfold correctionVariation
    rw [same_correction hc hw i]
    simp_rw [norm_smul,fun x => Real.norm_of_nonneg (a.density_pos ht x i)]
    rw [integral_mul_const,a.label_mass]
  calc
    _ = ‖(∑ i : I, a.m i t) • D‖ := by
      simp_rw [hf]
      rw [norm_smul,Real.norm_of_nonneg (Finset.sum_nonneg (s := Finset.univ) fun (i : I) _ => a.pos i t ht),
        Finset.sum_mul]
    _ = ‖∑ i : I, ∫ x, a.labelDensity t x i • (Z x * cutSlope γ a H₀ w t i * (Z x)⁻¹)‖ := by
      exact congrArg norm (cut_average_smul (m := fun i : I => a.m i t)
        (q := fun i x => a.labelDensity t x i) (fun i x => a.density_pos ht x i)
        (fun i => (a.label_spec ht i).2.2) (fun i => a.label_mass i) Z
        (fun i => cutSlope γ a H₀ w t i))
    _ ≤ _ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      norm_integral_le_integral_norm _)

theorem group_cut_variation (hc : IsCutProfile H₀) (hw : 0 < w) (ht : t ∈ Icc 0 H)
    (hM : 0 ≤ M) (hz : ∀ x, ‖stateMatrix γ (U t x)‖ ≤ M)
    (hi : ∀ x, ‖(stateMatrix γ (U t x))⁻¹‖ ≤ M) :
    let I := waveGroup a H₀ w t l
    (∑ i : I, cutVariation γ a U H₀ w t i) +
      (∑ i : I, correctionVariation γ a U H₀ w t i) ≤
      2*M^2 * (∑ i : I, a.m i t * ‖cutSlope γ a H₀ w t i‖) := by
  intro I
  rw [mul_assoc,two_mul,Finset.mul_sum]
  have h := Finset.sum_le_sum (s := Finset.univ) fun (i : I) _ =>
    cut_variation_le (a := a) (l := i) (w := w) (H₀ := H₀) ht hM hz hi
  exact add_le_add h ((correction_variation_le (l := l) hc hw ht).trans h)

theorem GroupBounds.cut_variation
    (hb : GroupBounds γ C H₀ w (fun i => a.X i 0) (fun i => a.m i t) t l)
    (hc : IsCutProfile H₀) (hw : 0 < w) (ht : t ∈ Icc 0 H)
    (hM : 0 ≤ M) (hz : ∀ x, ‖stateMatrix γ (U t x)‖ ≤ M)
    (hi : ∀ x, ‖(stateMatrix γ (U t x))⁻¹‖ ≤ M) :
    let I := waveGroup a H₀ w t l
    let p := groupWeight H₀ w (fun i => a.X i 0)
    (∑ i : I, cutVariation γ a U H₀ w t i) +
      (∑ i : I, correctionVariation γ a U H₀ w t i) ≤
      2*M^2 * (C*(∑ i : I, a.m i t)*(∑ i : I, ∑ j : I, if i < j then
        a.m i t * a.m j t * |deriv (fun s => p s i j) t| else 0)) := by
  intro I p
  have h := hb.1
  rw [group_class_mass] at h
  exact (group_cut_variation (a := a) (l := l) hc hw ht hM hz hi).trans
    (mul_le_mul_of_nonneg_left h (by positivity))


/-- Sum an inequality once per positive-weight class. -/
theorem wave_group_sum_le (hc : IsCutProfile H₀) (hw : 0 < w) {f g : Fin L → ℝ}
    (h : ∀ l : Fin L, (∑ i : waveGroup a H₀ w t l, f i) ≤
      ∑ i : waveGroup a H₀ w t l, g i) : (∑ i, f i) ≤ ∑ i, g i := by
  let Y := fun i => a.X i 0
  let p := groupWeight H₀ w Y t
  let G (l : Fin L) := Finset.univ.filter fun i => 0 < p l i
  have he := group_equivalence hc hw Y t
  have hf (l i : Fin L) : i ∈ Finset.univ.filter (fun i => G i = G l) ↔ 0 < p l i := by
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h'
      have hi : i ∈ G i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.refl _⟩
      rw [h'] at hi
      exact (Finset.mem_filter.mp hi).2
    intro hp
    ext j
    simp only [G,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨he.trans hp,he.trans (he.symm hp)⟩
  rw [← Finset.sum_fiberwise Finset.univ G f,← Finset.sum_fiberwise Finset.univ G g]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases h' : ∃ l, G l = s
  · obtain ⟨l,rfl⟩ := h'
    rw [Finset.sum_subtype _ (hf l) f,Finset.sum_subtype _ (hf l) g]
    exact h l
  have hz : Finset.univ.filter (fun i => G i = s) = ∅ := by
    ext i
    simp [show G i ≠ s from fun hi => h' ⟨i,hi⟩]
  rw [hz,Finset.sum_empty,Finset.sum_empty]

theorem total_cut_variation (hc : IsCutProfile H₀) (hw : 0 < w) (ht : t ∈ Icc 0 H)
    (hM : 0 ≤ M) (hz : ∀ x, ‖stateMatrix γ (U t x)‖ ≤ M)
    (hi : ∀ x, ‖(stateMatrix γ (U t x))⁻¹‖ ≤ M) :
    (∑ i, cutVariation γ a U H₀ w t i) + (∑ i, correctionVariation γ a U H₀ w t i) ≤
      2*M^2 * cutSpeedSum γ (groupWeight H₀ w (fun i => a.X i 0)) (fun s i => a.m i s) t := by
  rw [← Finset.sum_add_distrib,cutSpeedSum,Finset.mul_sum]
  apply wave_group_sum_le (a := a) (t := t) hc hw
  intro l
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact group_cut_variation (a := a) (l := l) hc hw ht hM hz hi

end Glass
