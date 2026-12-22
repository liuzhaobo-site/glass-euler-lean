import Paper.Sections.Transverse
import Mathlib.Analysis.Convolution

/-! §9. Overlaps of translated probability shapes. The relative position
is the centre of the second shape minus that of the first one. -/
noncomputable section
open Set MeasureTheory
namespace Glass

def overlapDensity (φ ψ : ℝ → ℝ) (d : ℝ) := ∫ x : ℝ, φ x * ψ (x-d)

variable {φ ψ : ℝ → ℝ}

theorem overlapDensity_convolution (φ ψ : ℝ → ℝ) :
    overlapDensity φ ψ =
      convolution φ (fun x => ψ (-x)) (ContinuousLinearMap.mul ℝ ℝ) volume := by
  funext d
  rw [convolution_mul,overlapDensity]
  simp only [neg_sub]

theorem overlapDensity_nonneg (hp : ∀ x, 0 ≤ φ x) (hq : ∀ x, 0 ≤ ψ x) (d : ℝ) :
    0 ≤ overlapDensity φ ψ d :=
  integral_nonneg fun x => mul_nonneg (hp x) (hq (x-d))

theorem overlapDensity_compact (hp : HasCompactSupport φ) (hq : HasCompactSupport ψ) :
    HasCompactSupport (overlapDensity φ ψ) := by
  rw [overlapDensity_convolution]
  have h : HasCompactSupport (fun x : ℝ => ψ (-x)) := hq.comp_homeomorph (Homeomorph.neg ℝ)
  exact hp.convolution (ContinuousLinearMap.mul ℝ ℝ) h

theorem overlapDensity_continuous (hp : Continuous φ) (hpc : HasCompactSupport φ)
    (hq : Continuous ψ) (hqc : HasCompactSupport ψ) :
    Continuous (overlapDensity φ ψ) := by
  rw [overlapDensity_convolution]
  have h : HasCompactSupport (fun x : ℝ => ψ (-x)) := hqc.comp_homeomorph (Homeomorph.neg ℝ)
  have hi : Integrable φ := hp.integrable_of_hasCompactSupport hpc
  exact h.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    hi.locallyIntegrable (hq.comp continuous_neg)

theorem overlapDensity_integrable (hp : Continuous φ) (hpc : HasCompactSupport φ)
    (hq : Continuous ψ) (hqc : HasCompactSupport ψ) :
    Integrable (overlapDensity φ ψ) :=
  (overlapDensity_continuous hp hpc hq hqc).integrable_of_hasCompactSupport
    (overlapDensity_compact hpc hqc)

theorem overlapDensity_integral (hp : Continuous φ) (hpc : HasCompactSupport φ)
    (hq : Continuous ψ) (hqc : HasCompactSupport ψ)
    (hi : (∫ x, φ x) = 1) (hj : (∫ x, ψ x) = 1) :
    (∫ d, overlapDensity φ ψ d) = 1 := by
  have h₁ : Integrable φ := hp.integrable_of_hasCompactSupport hpc
  have h₂ : Integrable (fun x => ψ (-x)) :=
    (hq.comp continuous_neg).integrable_of_hasCompactSupport (hqc.comp_homeomorph (Homeomorph.neg ℝ))
  rw [overlapDensity_convolution, integral_convolution _ h₁ h₂,integral_neg_eq_self,hi,hj]
  exact one_mul _

theorem overlapDensity_zero {r d : ℝ}
    (hp : ∀ x, r ≤ |x| → φ x = 0) (hq : ∀ x, r ≤ |x| → ψ x = 0)
    (hd : 2*r ≤ |d|) : overlapDensity φ ψ d = 0 := by
  have h : ∀ x, φ x * ψ (x-d) = 0 := by
    intro x
    rcases le_or_gt r |x| with hx|hx
    · rw [hp x hx,zero_mul]
    have ht : |d| ≤ |x| + |x-d| := by
      rw [abs_sub_comm x d]
      simpa using abs_sub_le x 0 (x-d)
    rw [hq (x-d) (by linarith),mul_zero]
  simp only [overlapDensity,h,integral_zero]

theorem overlapDensity_integrand (hp : Continuous φ) (hpc : HasCompactSupport φ)
    (hq : Continuous ψ) (a b : ℝ) :
    Integrable (fun x => φ (x-a) * ψ (x-b)) := by
  have ha : HasCompactSupport (fun x => φ (x-a)) := by
    simp only [sub_eq_add_neg]
    exact hpc.comp_homeomorph (Homeomorph.addRight (-a))
  exact ((hp.comp (continuous_id.sub continuous_const)).mul
    (hq.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport ha.mul_right

theorem overlapDensity_translate (φ ψ : ℝ → ℝ) (a b : ℝ) :
    (∫ x, φ (x-a) * ψ (x-b)) = overlapDensity φ ψ (b-a) := by
  rw [← integral_add_right_eq_self (fun x => φ (x-a) * ψ (x-b)) a,overlapDensity]
  simp only [add_sub_cancel_right,show ∀ x : ℝ, x+a-b = x-(b-a) by intro x; ring]

/-- Application to a pair whose relative position increases with secant
slope at least g. No identical-shape or symmetry hypothesis is needed. -/
theorem overlapDensity_transverse {H g : ℝ} {X Y : ℝ → ℝ}
    (hH : 0 ≤ H) (hg : 0 < g)
    (hY : ContinuousOn Y (Icc 0 H)) (hX : ContinuousOn X (Icc 0 H))
    (hgap : ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H, s ≤ t →
      g*(t-s) ≤ (Y t-X t) - (Y s-X s))
    (hp : Continuous φ) (hpc : HasCompactSupport φ)
    (hq : Continuous ψ) (hqc : HasCompactSupport ψ)
    (hn : ∀ x, 0 ≤ φ x) (hm : ∀ x, 0 ≤ ψ x)
    (hi : (∫ x, φ x) = 1) (hj : (∫ x, ψ x) = 1) :
    (∫ t in Icc 0 H, ∫ x, φ (x-X t) * ψ (x-Y t)) ≤ 1/g := by
  simp_rw [overlapDensity_translate]
  exact transverse hH hg hY hX hgap (overlapDensity_continuous hp hpc hq hqc)
    (overlapDensity_nonneg hn hm) (overlapDensity_integral hp hpc hq hqc hi hj)

end Glass
