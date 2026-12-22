import Paper.Sections.DesignatedBirth
import Paper.Sections.BirthFactor
import Paper.Sections.ScaleTarget

/-! §9.2. The constant depends on the gas, bracket and total rate bounds,
and on the constant in the quadratic sharing estimate. -/
noncomputable section
open Set MeasureTheory Real
namespace Glass
variable {γ h A K u v H r s w c τ y b c₀ C : ℝ} {φ X Y ma md B m R : ℝ → ℝ}

def amountCoeff (γ h A K : ℝ) :=
  exp (-K) * birthCoeff γ h A (exp (-K)) / 12

theorem amountCoeff_pos (hg : 1 < γ) (hh : 0 < h) (hA : 0 < A) (K : ℝ) :
    0 < amountCoeff γ h A K :=
  div_pos (mul_pos (exp_pos _) (birthCoeff_pos hg hh hA (exp_pos _))) (by norm_num)

/-- Balance for the receiving stationary label. -/
structure StationaryBalance (K H : ℝ) (m R B : ℝ → ℝ) : Prop where
  mass : AbsolutelyContinuousOnInterval m 0 H
  start : 0 ≤ m 0
  rate : IntervalIntegrable R volume 0 H
  births : IntervalIntegrable B volume 0 H
  sign : ∀ᵐ t ∂volume.restrict (Icc 0 H), 0 ≤ B t
  ode : ∀ᵐ t ∂volume.restrict (Icc 0 H), deriv m t = R t*m t+B t
  bound : (∫ t in (0:ℝ)..H, |R t|) ≤ K

theorem stationary_amount (hg : 1 < γ) (hh : 0 < h) (hA : 0 < A)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hφ : IsLeafKernel φ) (hr : 0 < r) (hs : 0 < s)
    (hw : 0 < w) (hy : |y-c| ≤ w)
    (hc : CellCrossing γ h A (exp (-K)) u v H r s w c τ φ X Y ma md B)
    (hm : StationaryBalance K H m R B) :
    amountCoeff γ h A K * v^3 * u / w ≤ m H * leafShape φ (2*w) (y-c) := by
  have hH := hc.time.1.trans hc.time.2
  have hb := designated_birth hg hh hA (exp_pos _) hu hv hφ hr hs hc hm.births
  have hl := (birth_factor hH hm.mass hm.start hm.rate hm.births hm.sign hm.ode hm.bound).1
  have h₁ := (mul_le_mul_of_nonneg_left (hb.trans (le_add_of_nonneg_left hm.start))
    (exp_pos (-K)).le).trans hl
  have := birthCoeff_pos hg hh hA (exp_pos (-K))
  calc
    _ = exp (-K) * (birthCoeff γ h A (exp (-K)) * v^3 * u * (1/3)) * (1/(4*w)) := by
      unfold amountCoeff
      ring
    _ ≤ _ := mul_le_mul h₁ (leafShape_stationary hφ hw hy) (by positivity)
      (le_trans (by positivity) h₁)

def shareCoeff (γ h A K C : ℝ) := amountCoeff γ h A K / max 1 (4096*C)

theorem shareCoeff_pos (hg : 1 < γ) (hh : 0 < h) (hA : 0 < A) (K C : ℝ) :
    0 < shareCoeff γ h A K C :=
  div_pos (amountCoeff_pos hg hh hA K) (lt_of_lt_of_le one_pos (le_max_left _ _))

/-- Both inequalities in (9.4), at any time H after the overlap. -/
theorem generation_amount {ι : Type*} [Fintype ι] {n : ℕ}
    (hg : 1 < γ) (hh : 0 < h) (hA : 0 < A) (hc₀ : 0 < c₀) (hb : 0 < b)
    (W : ℕ → ι → ℝ) (hW : ∀ j < n, ∀ i, 0 ≤ W j i)
    (hbase : (∑ i, W 0 i) ≤ c₀*b^6)
    (hshare : ∀ j, j+1 < n → (∑ i, W (j+1) i) ≤ C*(generationMass c₀ b j)^2)
    (j : ℕ) (hj : j < n) (i : ι)
    (hφ : IsLeafKernel φ) (hr : 0 < r) (hs : 0 < s)
    (hw : 0 < w) (hy : |y-c| ≤ w)
    (hc : CellCrossing γ h A (exp (-K)) (scaledTarget (W j) (generationMass c₀ b j) i)
      (b/4^j) H r s w c τ φ X Y ma md B)
    (hm : StationaryBalance K H m R B) :
    let u := scaledTarget (W j) (generationMass c₀ b j) i
    shareCoeff γ h A K C / √c₀ * (W j i / w) ≤ amountCoeff γ h A K * (b/4^j)^3 * u / w ∧
    amountCoeff γ h A K * (b/4^j)^3 * u / w ≤ m H * leafShape φ (2*w) (y-c) := by
  have hM : 0 < generationMass c₀ b j := by unfold generationMass; positivity
  have hu := scaledTarget_nonneg hM (hW j hj) i
  have hl := generation_target_lower hc₀ hb W hW hbase hshare j hj i
  have hd : 0 < max 1 (4096*C) := one_pos.trans_le (le_max_left _ _)
  have := amountCoeff_pos hg hh hA K
  refine ⟨?_,stationary_amount hg hh hA hu (by positivity) hφ hr hs hw hy hc hm⟩
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ amountCoeff γ h A K * (b/4^j)^3)) hw.le)
  apply le_of_eq
  unfold shareCoeff generationMass
  field_simp

theorem zero_generation_cover {D W q : ℝ} (hD : 0 < D) (hc₀ : 0 < c₀) (hsmall : c₀ ≤ D^2)
    (hw : 0 < w) (hW : 0 ≤ W) (hq : D / √c₀ * (W / w) ≤ q) : W/w ≤ q := by
  have hl := (Real.sqrt_le_iff.mpr ⟨hD.le,hsmall⟩)
  exact (le_mul_of_one_le_left (by positivity) ((one_le_div (sqrt_pos.mpr hc₀)).mpr hl)).trans hq

end Glass

