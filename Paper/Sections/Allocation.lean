import Paper.Defs.Gas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Inversion in components (3,2) of the allocation equations (7.6). -/

noncomputable section
namespace Glass

/-- The two rows have been reordered to put the acoustic component first. -/
structure NearCrossing (h a b c d : ℝ) : Prop where
  pos : 0 < h
  row₁ : |a + 2*h| ≤ h/4
  mix₁ : |b| ≤ 1/4
  mix₂ : |c| ≤ h/4
  row₂ : |d + 1| ≤ 1/4

def crossingEq (a b c d p q f y : ℝ) : Prop :=
  a*f + b*y = p ∧ c*f + d*y = q

variable {h a b c d ε p q z u v f y : ℝ}

theorem NearCrossing.of_error (hh : 0 < h) (he : ε ≤ min (h/4) (1/4))
    (ha : |a + 2*h| ≤ ε) (hb : |b| ≤ ε) (hc : |c| ≤ ε) (hd : |d + 1| ≤ ε) :
    NearCrossing h a b c d :=
  ⟨hh, ha.trans (le_min_iff.mp he).1, hb.trans (le_min_iff.mp he).2,
    hc.trans (le_min_iff.mp he).1, hd.trans (le_min_iff.mp he).2⟩

theorem NearCrossing.det (H : NearCrossing h a b c d) :
    h ≤ a*d - b*c ∧ a*d - b*c ≤ 3*h := by
  have hh := H.pos
  obtain ⟨ha, ha'⟩ := abs_le.mp H.row₁
  obtain ⟨hd, hd'⟩ := abs_le.mp H.row₂
  have hbc : |b*c| ≤ 1/4*(h/4) := by
    rw [abs_mul]
    exact mul_le_mul H.mix₁ H.mix₂ (abs_nonneg _) (by norm_num)
  have hl := mul_le_mul (show 7*h/4 ≤ -a by linarith) (show (3:ℝ)/4 ≤ -d by linarith)
    (by norm_num) (by linarith)
  have hu := mul_le_mul (show -a ≤ 9*h/4 by linarith) (show -d ≤ 5/4 by linarith)
    (by linarith) (by positivity)
  constructor
  · linarith only [hl, (abs_le.mp hbc).2, hh]
  · linarith only [hu, (abs_le.mp hbc).1, hh]

/-- Uniqueness is among *all* solutions of the two linear equations. -/
theorem NearCrossing.solve (H : NearCrossing h a b c d) (p q : ℝ) :
    ∃ f y : ℝ, crossingEq a b c d p q f y ∧
      ∀ F Y, crossingEq a b c d p q F Y → F = f ∧ Y = y := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![a,b;c,d]
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    simpa [A, Matrix.det_fin_two] using (H.pos.trans_le H.det.1).ne'
  have hb : Function.Bijective A.mulVec :=
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr hA, Matrix.mulVec_surjective_iff_isUnit.mpr hA⟩
  have eq (w : Fin 2 → ℝ) :
      A.mulVec w = ![p,q] ↔ crossingEq a b c d p q (w 0) (w 1) := by
    simp [funext_iff, Fin.forall_fin_two, A, crossingEq, dotProduct, Fin.sum_univ_two]
  obtain ⟨w, hw, hw'⟩ := hb.existsUnique ![p,q]
  refine ⟨w 0, w 1, (eq w).mp hw, fun F Y hFY => ?_⟩
  have he := hw' ![F,Y] ((eq _).mpr hFY)
  exact ⟨congrFun he 0, congrFun he 1⟩

/-- Both a,d and a,k rows have a negative third component before correction.
The half-size correction is allowed in both components simultaneously. -/
theorem NearCrossing.estimate (H : NearCrossing h a b c d) (hz : 0 ≤ z)
    (hu : |u| ≤ z/2) (hv : |v| ≤ z/2) (he : crossingEq a b c d (-z+u) v f y) :
    z / (12*h) ≤ f ∧ f ≤ 2*z / h ∧ |y| ≤ 18*h*f := by
  have hh := H.pos
  have hdet := hh.trans_le H.det.1
  obtain ⟨hd, hd'⟩ := abs_le.mp H.row₂
  obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
  have hbv : |b*v| ≤ 1/4*(z/2) := by
    rw [abs_mul]
    exact mul_le_mul H.mix₁ hv (abs_nonneg _) (by norm_num)
  have hl := mul_le_mul (show z/2 ≤ z-u by linarith) (show (3:ℝ)/4 ≤ -d by linarith)
    (by norm_num) (by linarith)
  have ht := mul_le_mul (show z-u ≤ 3*z/2 by linarith) (show -d ≤ 5/4 by linarith)
    (by linarith) (by positivity)
  have hf : (a*d - b*c)*f = (z-u)*(-d) - b*v := by
    linear_combination d * he.1 - b * he.2
  have hfl : z/4 ≤ (a*d - b*c)*f := by
    linarith only [hf, hl, (abs_le.mp hbv).2]
  have hft : (a*d - b*c)*f ≤ 2*z := by
    linarith only [hf, ht, (abs_le.mp hbv).1]
  have hfp : 0 ≤ f := nonneg_of_mul_nonneg_right (le_trans (by positivity) hfl) hdet
  have h₁ : z / (12*h) ≤ f := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hfl, mul_le_mul_of_nonneg_right H.det.2 hfp]
  have h₂ : f ≤ 2*z / h := by
    rw [le_div_iff₀ hh]
    linarith only [hft, mul_le_mul_of_nonneg_right H.det.1 hfp]
  refine ⟨h₁, h₂, ?_⟩
  have hdy : |d| * |y| ≤ z/2 + h/4 * f := by
    rw [← abs_mul, show d*y = v - c*f by linarith only [he.2]]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg hfp]
    exact add_le_add hv (mul_le_mul_of_nonneg_right H.mix₂ hfp)
  have hdn : (3:ℝ)/4 ≤ |d| := by linarith only [hd', neg_le_abs d]
  linarith only [hdy, mul_le_mul_of_nonneg_right hdn (abs_nonneg y),
    (div_le_iff₀ (by positivity : 0 < 12*h)).mp h₁, mul_nonneg hh.le hfp]

/-- The stationary/d row has the opposite sign, so the charge is -f. -/
theorem NearCrossing.charge (H : NearCrossing h a b c d) (hz : 0 ≤ z)
    (hu : |u| ≤ z/2) (hv : |v| ≤ z/2) (he : crossingEq a b c d (z+u) v f y) :
    z / (12*h) ≤ -f ∧ -f ≤ 2*z / h ∧ |y| ≤ 18*h*(-f) := by
  have e : crossingEq a b c d (-z + -u) (-v) (-f) (-y) :=
    ⟨by linarith only [he.1], by linarith only [he.2]⟩
  simpa only [abs_neg] using H.estimate hz (by rwa [abs_neg]) (by rwa [abs_neg]) e

/-- In (7.6) take σ = 1 for a,d and a,k, and σ = -1 for k,d. Given the
bracket bounds in terms of the input densities, this yields the three
signed allocation bounds, with constants independent of the densities. -/
theorem NearCrossing.solve_signed (H : NearCrossing h a b c d)
    {σ A B q₁ q₂ : ℝ} (hs : σ = 1 ∨ σ = -1) (hA : 0 < A) (hB : 0 < B)
    (h₁ : 0 ≤ q₁) (h₂ : 0 ≤ q₂) (hl : A*(q₁*q₂) ≤ z) (hr : z ≤ B*(q₁*q₂))
    (hu : |u| ≤ z/2) (hv : |v| ≤ z/2) :
    ∃ f y : ℝ, crossingEq a b c d (-σ*z+u) v f y ∧
      (∀ F Y, crossingEq a b c d (-σ*z+u) v F Y → F = f ∧ Y = y) ∧
      0 < A/(12*h) ∧ 0 < 2*B/h ∧
      A/(12*h)*(q₁*q₂) ≤ σ*f ∧ σ*f ≤ 2*B/h*(q₁*q₂) ∧ |y| ≤ 18*h*|f| := by
  obtain ⟨f,y,he,hun⟩ := H.solve (-σ*z+u) v
  have hh := H.pos
  have hz : 0 ≤ z := le_trans (by positivity) hl
  have hb : z/(12*h) ≤ σ*f ∧ σ*f ≤ 2*z/h ∧ |y| ≤ 18*h*(σ*f) := by
    rcases hs with rfl | rfl
    · simp only [neg_mul, one_mul] at he ⊢
      exact H.estimate hz hu hv he
    · simp only [neg_neg, one_mul, neg_one_mul] at he ⊢
      exact H.charge hz hu hv he
  refine ⟨f, y, he, hun, by positivity, by positivity, ?_, ?_, ?_⟩
  · apply le_trans _ hb.1
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hl (by positivity)
  · apply le_trans hb.2.1
    rw [div_mul_eq_mul_div, mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num)) hh.le
  · apply le_trans hb.2.2
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases hs with rfl | rfl
    · simpa only [one_mul] using le_abs_self f
    · simpa only [neg_one_mul] using neg_le_abs f

/-- The stationary coefficient in row a,d is exactly -1. -/
theorem crossingEq.stationary (he : crossingEq a b c (-1) p 0 f y) :
    y = c*f := by linarith only [he.2]

/-- (7.7) with D the indicator of designation and r the entropy derivative
at the mass of the assigned principal d wave. -/
theorem crossingEq.designated {l D r C m : ℝ} (he : crossingEq a b (l+D*r) (-1) p 0 f y)
    (hl : 0 ≤ l) (hl' : l ≤ C*m^2) (hf : 0 ≤ f) :
    y = l*f + D*r*f ∧ 0 ≤ l*f ∧ l*f ≤ C*m^2*f :=
  ⟨he.stationary.trans (add_mul _ _ _), mul_nonneg hl hf, mul_le_mul_of_nonneg_right hl' hf⟩

end Glass
