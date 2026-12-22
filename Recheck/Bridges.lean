import RateMap12
import Paper.Sections.LieDefs
import Paper.Sections.ProjectionCost
import Paper.Sections.Speed
import Mathlib.Analysis.Matrix.Normed

open Glass Set
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace Recheck21

-- TeX 493,539–551. The radius uses a translation, not a general matrix.
theorem translation_norm (z : ℝ) : ‖triLie 0 z 0‖ = |z| := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp [triLie, Fin.sum_univ_succ, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

theorem frob_entry (A : GasMatrix) (i j : Fin 3) : |A i j| ≤ ‖A‖ := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  apply Real.le_sqrt_of_sq_le
  simp only [Real.rpow_two, Real.norm_eq_abs]
  exact (Finset.single_le_sum (f := fun k => |A i k| ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun l => ∑ k, |A l k| ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem frob_projection (z : ℝ) (D : GasMatrix) :
    let r := ‖triLie 0 z 0‖ / 2
    (∀ i j, |clipBall r D i j| ≤ |z|/2) ∧
    projectionLoss r D ≤ ‖D‖ ∧ (‖D‖ ≤ |z|/2 → clipBall r D = D) := by
  rw [translation_norm]
  have h : 0 ≤ |z| / 2 := by positivity
  refine ⟨fun i j => (frob_entry _ i j).trans ?_, projectionLoss_le h D,
    fun u => clipBall_id u⟩
  rw [clipBall_norm, max_eq_left h]
  exact min_le_left _ _

-- TeX 573–584. Zero prelaunch mass makes the two conventions agree.
theorem before_launch (τ : ℝ) (m X φ c : ℝ → ℝ) (t x : ℝ) :
    let q := fun y => launchMass τ m t * φ (x-y)
    q (launchD τ X t) = q (X (max t τ)) ∧
    (if t < τ then -1 else c t) * q (launchD τ X t) =
    (if t < τ then 0 else c t) * q (X (max t τ)) := by
  by_cases h : t < τ
  · simp [h, launchMass]
  · simp [h, launchD_after (not_lt.mp h), max_eq_left (not_lt.mp h)]

-- TeX 276, 336, 407–411. Same reduced constant in both bounds.
theorem radius {C μ b j n p : ℝ} (hC : 1 ≤ C) (hμ : 0 < μ) (hn : p ≤ C*n)
    (hj : j*b^2 ≤ μ/C) (hi : n ≤ μ/C*j*b^3) :
    0 < μ/C ∧ j*b^2 ≤ μ ∧ p ≤ μ*j*b^3 := by
  have hc : 0 < C := by linarith
  refine ⟨by positivity, hj.trans (div_le_self hμ.le hC),
    hn.trans ((mul_le_mul_of_nonneg_left hi hc.le).trans_eq ?_)⟩
  field_simp

-- TeX 686–700. Absorption must precede the choice of the fine mesh.
theorem absorb {C V M tail A B : ℝ} (hc : 0 ≤ C) (hv : 0 ≤ V)
    (hp : 0 ≤ M) (h : C*V^4 ≤ 1/2) (ht : tail ≤ M)
    (ha : A ≤ C*V^3*(M+V*A+tail)) (hb : B ≤ C*(M+V*A)) :
    A ≤ 4*C*V^3*M ∧ B ≤ 3*C*M := by
  have hA : A ≤ 4*C*V^3*M := by
    rcases le_total A 0 with h0|h0
    · exact h0.trans (by positivity)
    linarith only [ha, mul_le_mul_of_nonneg_left ht (show 0 ≤ C*V^3 by positivity),
      mul_le_mul_of_nonneg_right h h0]
  refine ⟨hA, hb.trans (le_trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left hA hv) M) hc) ?_)⟩
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ C*M by positivity)]

open Glass.Reverse12.Weighted.RateMap

-- (5.11)–(5.13). Row with the Frobenius projection, both load signs.
theorem projected_solve {γ a b σ q p z h D : ℝ} {A O I C U : GasMatrix}
    (g : Geometry γ h D A O I C) (hs : σ = 1 ∨ σ = -1)
    (ha : 0 < a) (hb : 0 < b) (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hz : z ∈ Icc (a*q*p) (b*q*p)) (hu : LinearColumn γ 0 U) :
    let R := triLie 0 (-σ*z) 0
    let T := R - clipBall (‖R‖/2) U
    SolvedEntry h b σ q p D (force (rowColumn D A O I) C T)
      (entropyRate (rowColumn D A O I) C T) A O I C T := by
  have h₀ : 0 ≤ z := le_trans (by positivity) hz.1
  let R := triLie 0 (-σ*z) 0
  let P := clipBall (‖R‖/2) U
  have he : |(-σ*z)| = z := by
    rw [abs_mul,abs_neg,abs_of_nonneg h₀]
    rcases hs with rfl|rfl <;> norm_num
  have hP : P = gasGenerator γ 0 (P 2 2) (P 0 1) := by
    let t := max (‖R‖/2) 0 / max (max (‖R‖/2) 0) ‖U‖
    change t • U = gasGenerator γ 0 (t * U 2 2) (t * U 0 1)
    conv => lhs; rw [hu]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [triLie,gasGenerator]; ring
  have hbnd : ∀ i j, |P i j| ≤ z/2 := by
    simpa only [he] using (frob_projection (-σ*z) U).1
  refine solve g hs ha hb hq hp (Or.inr ⟨z,-P 0 1,-P 2 2,hz,?_,?_,?_⟩)
  · rw [abs_neg]; exact hbnd _ _
  · rw [abs_neg]; exact hbnd _ _
  change triLie 0 (-σ*z) 0 - P = _
  conv => lhs; rw [hP]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triLie,gasGenerator,sub_eq_add_neg]
end Recheck21
