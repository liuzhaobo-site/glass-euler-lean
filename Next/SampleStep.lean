import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set
namespace Glass

/-- Midpoint of the half-open mesh cell containing x, with n+1 cells per unit. -/
noncomputable def sampleAt (n : ℕ) (x : ℝ) : ℝ :=
  ((⌊x*((n:ℝ)+1)⌋ : ℝ) + 1/2) / ((n:ℝ)+1)

theorem sampleAt_mono (n : ℕ) : Monotone (sampleAt n) := by
  intro x y h
  have hn : 0 < (n:ℝ)+1 := by positivity
  exact div_le_div_of_nonneg_right (add_le_add_left
    (Int.cast_le.mpr (Int.floor_mono (mul_le_mul_of_nonneg_right h hn.le))) _) hn.le

private theorem sampleIndex_mem (n : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    ⌊x*((n:ℝ)+1)⌋ ∈ Icc (0:ℤ) n := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  refine ⟨Int.floor_nonneg.mpr (mul_nonneg hx.1.le hn.le),?_⟩
  rw [← Int.lt_add_one_iff,Int.floor_lt,Int.cast_add,Int.cast_natCast,Int.cast_one]
  simpa only [one_mul] using mul_lt_mul_of_pos_right hx.2 hn

theorem sampleAt_mem (n : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    sampleAt n x ∈ Ioo 0 1 := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  have ht : (⌊x*((n:ℝ)+1)⌋ : ℝ) ∈ Icc (0:ℝ) n := by
    obtain ⟨h₁,h₂⟩ := sampleIndex_mem n hx
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  unfold sampleAt
  exact ⟨div_pos (by linarith only [ht.1]) hn,(div_lt_iff₀ hn).mpr (by linarith only [ht.2])⟩

theorem sampleAt_close (n : ℕ) (x : ℝ) : |sampleAt n x-x| ≤ 1/((n:ℝ)+1) := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  rw [sampleAt,div_sub' hn.ne',abs_div,abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  exact abs_le.mpr ⟨by linarith only [Int.lt_floor_add_one (x*((n:ℝ)+1))],
    by linarith only [Int.floor_le (x*((n:ℝ)+1))]⟩

theorem sampleAt_finite (n : ℕ) : Set.Finite (sampleAt n '' Ioo 0 1) := by
  let midpoint := fun k : ℤ => ((k:ℝ)+1/2) / ((n:ℝ)+1)
  apply ((finite_Icc (0:ℤ) (n:ℤ)).image midpoint).subset
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,sampleIndex_mem n hx,rfl⟩

theorem sampleAt_measurable (n : ℕ) : Measurable (sampleAt n) :=
  (sampleAt_mono n).measurable

theorem sampleAt_variation {E : Type*} [MetricSpace E] (n : ℕ) (f : ℝ → E) :
    eVariationOn (f ∘ sampleAt n) (Ioo 0 1) ≤ eVariationOn f (Ioo 0 1) :=
  eVariationOn.comp_le_of_monotoneOn f _ ((sampleAt_mono n).monotoneOn _)
    (fun _ hx => sampleAt_mem n hx)

end Glass
