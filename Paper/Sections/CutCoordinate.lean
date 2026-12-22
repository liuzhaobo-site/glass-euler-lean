import Paper.Sections.TriColumn
import Paper.Sections.RowMatrix
import Paper.Sections.ProjectionCost

/-! §7.4. The correction in the middle row has zero first coordinate.
The projection and the zero-mass convention preserve this property. -/
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ : ℝ} {M : GasMatrix}

theorem cut_coordinate_Q (h : M = gasGenerator γ 0 (M 2 2) (M 0 1)) :
    columnQ γ M = 0 := by
  have hh := congrArg (fun A : GasMatrix => A 0 0) h
  change M 0 0 = alpha γ * 0 + beta γ * M 2 2 at hh
  simp only [columnQ,hh,mul_zero,zero_add,sub_self,zero_div]

theorem cut_coordinate_smul (a : ℝ) (h : M = gasGenerator γ 0 (M 2 2) (M 0 1)) :
    let P := a • M
    P = gasGenerator γ 0 (P 2 2) (P 0 1) := by
  dsimp only
  conv => lhs; rw [h]
  unfold gasGenerator
  rw [tri_scale]
  simp only [Matrix.smul_apply,smul_eq_mul,mul_zero,zero_add,mul_left_comm a]

theorem cut_coordinate_clip (R : ℝ) (h : M = gasGenerator γ 0 (M 2 2) (M 0 1)) :
    let P := clipBall R M
    P = gasGenerator γ 0 (P 2 2) (P 0 1) :=
  cut_coordinate_smul _ h

theorem cut_coordinate_sum {ι : Type*} [Fintype ι] (w : ι → ℝ) {D : ι → GasMatrix}
    (hd : ∀ i, D i = gasGenerator γ 0 (D i 2 2) (D i 0 1)) :
    let P := ∑ i, w i • D i
    P = gasGenerator γ 0 (P 2 2) (P 0 1) := by
  intro P
  have he (i) : D i 0 0 = beta γ * D i 2 2 := by
    simpa [gasGenerator,triLie] using congrArg (fun A : GasMatrix => A 0 0) (hd i)
  have hh : P 0 0 = beta γ * P 2 2 := by
    simp only [P,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,he,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  refine (weighted_tri w D (fun i => ?_)).trans ?_
  · rw [he]
    simpa only [gasGenerator,mul_zero,zero_add] using hd i
  · change triLie (P 0 0) (P 0 1) (P 2 2) = _
    rw [hh,gasGenerator,mul_zero,zero_add]

theorem cut_coordinate_deriv (hg : 1 < γ) {f : ℝ → ℝ} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) :
    let D := deriv (fun t => shockField γ (-1) (f t)) s
    D = gasGenerator γ 0 (D 2 2) (D 0 1) := by
  intro D
  let g := fun t => shockFieldS γ (-1) (f t)
  let v := fun t => shockFieldV γ (-1) (f t)
  have hs : DifferentiableAt ℝ g s :=
    ((shockFieldS_smooth hg (-1)).differentiable (by simp) _).comp _ hf
  have hv : DifferentiableAt ℝ v s :=
    ((shockFieldV_smooth hg (-1)).differentiable (by simp) _).comp _ hf
  have hd : HasDerivAt (fun t => shockField γ (-1) (f t))
      (gasGenerator γ 0 (deriv g s) (deriv v s)) s := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;> simp [shockField,gasGenerator,triLie]
    all_goals first
      | exact hs.hasDerivAt.const_mul (beta γ)
      | exact hs.hasDerivAt
      | exact hv.hasDerivAt
      | exact hasDerivAt_const s (0:ℝ)
  have he : D = gasGenerator γ 0 (deriv g s) (deriv v s) := hd.deriv
  rw [he]
  rfl

variable {Z : ℝ → GasMatrix}

theorem cut_coordinate (hg : 1 < γ)
    (hz : ∀ x, ∃ h t b : ℝ, h ≠ 0 ∧ b ≠ 0 ∧ Z x = triGroup h t b)
    (q : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (s : ℝ) (hf : ∀ x, DifferentiableAt ℝ (f x) s) :
    let D := fun x => deriv (fun t => shockField γ (-1) (f x t)) s
    let P := ∫ x, Z x * (q x • D x) * (Z x)⁻¹
    P = gasGenerator γ 0 (P 2 2) (P 0 1) := by
  intro D P
  let E := fun x => q x • D x
  have he (x) : E x = gasGenerator γ 0 (E x 2 2) (E x 0 1) :=
    cut_coordinate_smul (q x) (cut_coordinate_deriv hg (hf x))
  have ht : P = triLie (P 0 0) (P 0 1) (P 2 2) :=
    tri_column (D := E) hz (fun x => ⟨_,_,_,he x⟩)
  have hh : P 0 0 = beta γ * P 2 2 := by
    by_cases hi : Integrable (fun x => Z x * E x * (Z x)⁻¹)
    · have hd (x) : E x 1 0 = 0 := by rw [he x]; rfl
      have hs (x) : E x 0 0 = beta γ * E x 2 2 := by
        simpa [gasGenerator,triLie] using congrArg (fun A : GasMatrix => A 0 0) (he x)
      obtain ⟨ha,hb⟩ := column_entries hz hd hi
      change P 0 0 = _ at ha
      change P 2 2 = _ at hb
      rw [ha,hb]
      simp_rw [hs,integral_const_mul]
    · have hp : P = 0 := integral_undef hi
      simp [hp]
  refine ht.trans ?_
  rw [hh,gasGenerator,mul_zero,zero_add]

/-- In the application, the cut derivative is spatially constant on a
label and its coefficient is a translated, compactly supported shape. -/
theorem cut_coordinate_integrable (hc : Continuous Z) (hz : ∀ x, IsUnit (Z x))
    {q : ℝ → ℝ} (hq : Continuous q) (hs : HasCompactSupport q) (D : GasMatrix) :
    Integrable (fun x => Z x * (q x • D) * (Z x)⁻¹) := by
  have hc' : Continuous (fun x => (Z x)⁻¹) := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact continuous_iff_continuousAt.mpr fun x =>
      (differentiableAt_inverse (𝕜 := ℝ) (hz x)).continuousAt.comp hc.continuousAt
  have h : HasCompactSupport (Z * (q • (fun _ => D))) :=
    (hs.smul_right (f' := fun _ => D)).mul_left
  exact ((hc.mul (hq.smul continuous_const)).mul hc').integrable_of_hasCompactSupport
    (h.mul_right (f' := fun x => (Z x)⁻¹))

/-- The projected indicator times the per-mass sum has zero first
coordinate, including a zero group mass or a ball of radius zero. -/
theorem cut_coordinate_group (hg : 1 < γ)
    (hz : ∀ x, ∃ h t b : ℝ, h ≠ 0 ∧ b ≠ 0 ∧ Z x = triGroup h t b)
    {ι : Type*} [Fintype ι] (q f : ι → ℝ → ℝ) (s : ℝ)
    (hf : ∀ i, DifferentiableAt ℝ (f i) s) (m a R : ℝ) :
    let D := fun i => deriv (fun t => shockField γ (-1) (f i t)) s
    let P := m⁻¹ • ∑ i, ∫ x, Z x * (q i x • D i) * (Z x)⁻¹
    let Q := clipBall R (a • P)
    P = gasGenerator γ 0 (P 2 2) (P 0 1) ∧
    Q = gasGenerator γ 0 (Q 2 2) (Q 0 1) ∧ columnQ γ Q = 0 := by
  intro D P Q
  let B := fun i => ∫ x, Z x * (q i x • D i) * (Z x)⁻¹
  have hb (i) : B i = gasGenerator γ 0 (B i 2 2) (B i 0 1) :=
    cut_coordinate hg hz (q i) (fun _ => f i) s (fun _ => hf i)
  have hp : P = gasGenerator γ 0 (P 2 2) (P 0 1) := by
    apply cut_coordinate_smul
    simpa only [one_smul] using cut_coordinate_sum (fun _ => 1) hb
  have hq := cut_coordinate_clip R (cut_coordinate_smul a hp)
  exact ⟨hp,hq,cut_coordinate_Q hq⟩

end Glass
