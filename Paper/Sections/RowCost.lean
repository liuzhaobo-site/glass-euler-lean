import Paper.Sections.Allocation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr

/-! §7.4 and §8.2. Absolute cost of signed allocations, including the
extra ordinary d birth and subtraction at a designated crossing. -/
noncomputable section
open Finset
namespace Glass
variable {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]

def SplitLaw (u : ι → ℝ) : Prop := (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ 1

def rowAllocation (u v b k : ι → ℝ) (D f y : ℝ) (i : ι) :=
  u i*f + v i*((1+D)*f) - b i*(D*f) + k i*y

theorem split_cost {u : ι → ℝ} (hu : SplitLaw u) (f : ℝ) :
    ∑ i, |u i*f| ≤ |f| := by
  simp_rw [abs_mul,fun i => abs_of_nonneg (hu.1 i)]
  rw [← sum_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hu.2

theorem allocation_cost {u v b k : ι → ℝ} (hu : SplitLaw u) (hv : SplitLaw v)
    (hb : SplitLaw b) (hk : SplitLaw k) {D : ℝ} (hd : D = 0 ∨ D = 1) (f y : ℝ) :
    ∑ i, |rowAllocation u v b k D f y i| ≤ 4*|f| + |y| := by
  calc
    _ ≤ ∑ i, (|u i*f| + |v i*((1+D)*f)| + |b i*(D*f)| + |k i*y|) := by
      refine sum_le_sum fun i _ => ?_
      unfold rowAllocation
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ |f| + |(1+D)*f| + |D*f| + |y| := by
      simp only [sum_add_distrib]
      exact add_le_add (add_le_add (add_le_add (split_cost hu _) (split_cost hv _))
        (split_cost hb _)) (split_cost hk _)
    _ ≤ _ := by
      rcases hd with rfl|rfl <;> simp only [abs_mul] <;> norm_num <;> linarith [abs_nonneg f]

def spendCoeff (h A : ℝ) := (4 + 18*h) * (2*A/h)

theorem row_cost {u v b k : ι → ℝ} (hu : SplitLaw u) (hv : SplitLaw v)
    (hb : SplitLaw b) (hk : SplitLaw k) {D : ℝ} (hd : D = 0 ∨ D = 1)
    {h A a₁ a₂ a₃ a₄ f y z r s q p : ℝ} (hc : NearCrossing h a₁ a₂ a₃ a₄)
    (hz : 0 ≤ z) (hB : z ≤ A*(q*p)) (hr : |r| ≤ z/2) (hs : |s| ≤ z/2)
    (he : crossingEq a₁ a₂ a₃ a₄ (-z+r) s f y ∨ crossingEq a₁ a₂ a₃ a₄ (z+r) s f y) :
    ∑ i, |rowAllocation u v b k D f y i| ≤ spendCoeff h A * (q*p) := by
  have hh := hc.pos
  have hl : |f| ≤ 2*z/h ∧ |y| ≤ 18*h*|f| := by
    rcases he with he|he
    · obtain ⟨hl,hf,hy⟩ := hc.estimate hz hr hs he
      rw [abs_of_nonneg (le_trans (by positivity) hl)]
      exact ⟨hf,hy⟩
    obtain ⟨hl,hf,hy⟩ := hc.charge hz hr hs he
    rw [← abs_neg f,abs_of_nonneg (le_trans (by positivity) hl)]
    exact ⟨hf,hy⟩
  calc
    _ ≤ 4*|f| + |y| := allocation_cost hu hv hb hk hd f y
    _ ≤ (4+18*h)*|f| := by linarith [hl.2]
    _ ≤ (4+18*h)*(2*(A*(q*p))/h) := by
      exact mul_le_mul_of_nonneg_left (hl.1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hB (by norm_num)) hh.le)) (by positivity)
    _ = _ := by unfold spendCoeff; ring

theorem pair_cost {C : ℝ} (q : α → ℝ) (p : β → ℝ) (F : α → β → ι → ℝ)
    (h : ∀ a b, ∑ i, |F a b i| ≤ C*(q a*p b)) :
    ∑ i, |∑ a, ∑ b, F a b i| ≤ C*((∑ a, q a)*(∑ b, p b)) := by
  calc
    _ ≤ ∑ i, ∑ a, ∑ b, |F a b i| := by
      refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum fun a _ => abs_sum_le_sum_abs _ _
    _ = ∑ a, ∑ b, ∑ i, |F a b i| := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ a, ∑ b, C*(q a*p b) := sum_le_sum fun a _ => sum_le_sum fun b _ => h a b
    _ = _ := by simp_rw [← mul_sum,← sum_mul]

end Glass

