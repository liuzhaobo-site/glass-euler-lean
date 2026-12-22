import MixedGrid12
import Mathlib.Analysis.Calculus.MeanValue

/-! The one-sided rate of the exact two-grid functional. At a tie the
faster line governs the right derivative of the maximum. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology
namespace Glass.MixedGrid12
variable {n m : ℕ} {a b : SlabData} {v : ℕ → ℕ → ℝ} {l r T : ℝ}

def rightSpeed (x y s d : ℝ) :=
  if x < y then d else if y < x then s else max s d

private theorem line_deriv (a s t : ℝ) : HasDerivAt (fun z => a+s*z) s t := by
  simpa using (((hasDerivAt_id' t).const_mul s).const_add a)

theorem max_deriv (a b s d t : ℝ) :
    HasDerivWithinAt (fun z => max (a+s*z) (b+d*z))
      (rightSpeed (a+s*t) (b+d*t) s d) (Ici t) t := by
  unfold rightSpeed
  by_cases h : a+s*t < b+d*t
  · rw [ite_eq_left h]
    apply (line_deriv b d t).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [((line_deriv a s t).continuousAt.eventually_lt
      (line_deriv b d t).continuousAt h).filter_mono nhdsWithin_le_nhds] with z hz
    exact max_eq_right hz.le
  rw [ite_eq_right h]
  by_cases h' : b+d*t < a+s*t
  · rw [ite_eq_left h']
    apply (line_deriv a s t).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [((line_deriv b d t).continuousAt.eventually_lt
      (line_deriv a s t).continuousAt h').filter_mono nhdsWithin_le_nhds] with z hz
    exact max_eq_left hz.le
  rw [ite_eq_right h']
  rcases le_total s d with hs|hd
  · rw [max_eq_right hs]
    apply (line_deriv b d t).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hp := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (show t ≤ z from hz))
    exact max_eq_right (by linarith only [le_of_not_gt h',hp])
  rw [max_eq_left hd]
  apply (line_deriv a s t).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ self_mem_Ici
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hp := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr (show t ≤ z from hz))
  exact max_eq_left (by linarith only [le_of_not_gt h,hp])

def cost (a b : SlabData) (v : ℕ → ℕ → ℝ) (t : ℝ) :=
  value v (slabPos a t) (slabPos b t)

def rate (a b : SlabData) (v : ℕ → ℕ → ℝ) (t : ℝ) :=
  -form v a.s b.s (fun i j =>
    rightSpeed (slabPos a t i) (slabPos b t j) (a.s i) (b.s j))

theorem cost_continuous (a b : SlabData) (v : ℕ → ℕ → ℝ) :
    Continuous (cost a b v) := by
  unfold cost value form slabPos
  fun_prop

theorem cost_deriv (a b : SlabData) (v : ℕ → ℕ → ℝ) (t : ℝ) :
    HasDerivWithinAt (cost a b v) (rate a b v t) (Ici t) t := by
  have hx (i : Fin a.m) := (line_deriv (a.a i) (a.s i) t).hasDerivWithinAt
    (s := Ici t) |>.mul_const (dx v i.val 0)
  have hy (j : Fin b.m) := (line_deriv (b.a j) (b.s j) t).hasDerivWithinAt
    (s := Ici t) |>.mul_const (dy v 0 j.val)
  have hz (i : Fin a.m) (j : Fin b.m) :=
    (max_deriv (a.a i) (b.a j) (a.s i) (b.s j) t).mul_const (mixed v i.val j.val)
  have h₁ := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => hx i)
  have h₂ := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun j _ => hy j)
  have h₃ := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivWithinAt.fun_sum (u := Finset.univ) (fun j _ => hz i j))
  exact ((h₁.add h₂).add h₃).neg

theorem cost_growth (hl : l ≤ r) (h : ∀ t ∈ Ico l r, rate a b v t ≤ T) :
    cost a b v r ≤ cost a b v l + T*(r-l) := by
  let B := fun t => cost a b v l + T*(t-l)
  have hb : Continuous B := by unfold B; fun_prop
  have hb' (t : ℝ) : HasDerivAt B T t := by
    simpa [B] using ((((hasDerivAt_id' t).sub_const l).const_mul T).const_add (cost a b v l))
  exact image_le_of_deriv_right_le_deriv_boundary (cost_continuous a b v).continuousOn
    (fun t _ => cost_deriv a b v t) (by simp [B]) hb.continuousOn
    (B' := fun _ => T) (fun t _ => (hb' t).hasDerivWithinAt) h (right_mem_Icc.mpr hl)

theorem integral_growth (hl : l ≤ r)
    (ha : ∀ t ∈ Icc l r, Monotone (slabPos a t))
    (hb : ∀ t ∈ Icc l r, Monotone (slabPos b t))
    (h₀ : v 0 0 = 0) (h₁ : v a.m b.m = 0)
    (h : ∀ t ∈ Ico l r, rate a b v t ≤ T) :
    (∫ z, v (rank (slabPos a r) z) (rank (slabPos b r) z)) ≤
      (∫ z, v (rank (slabPos a l) z) (rank (slabPos b l) z)) + T*(r-l) := by
  have he (t : ℝ) (ht : t ∈ Icc l r) := (table_integral (ha t ht) (hb t ht) h₀ h₁).2
  rw [he r (right_mem_Icc.mpr hl),he l (left_mem_Icc.mpr hl)]
  exact cost_growth hl h

end Glass.MixedGrid12
