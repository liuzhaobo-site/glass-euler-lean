import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Inversion of a small displacement of the real line at each time. -/

noncomputable section
open Filter
open scoped Topology NNReal
namespace Glass.Tilt

def foot (D : ℝ → ℝ) := Function.invFun (fun x => x + D x)

private theorem foot_contract {D : ℝ → ℝ}
    (h : ∀ x y, |D x - D y| ≤ (1/2 : ℝ) * |x-y|) (z : ℝ) :
    ContractingWith ⟨(1/2:ℝ), by norm_num⟩ (fun x => z - D x) := by
  refine ⟨show (1/2 : ℝ) < 1 by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  change dist (z - D x) (z - D y) ≤ (1/2:ℝ) * dist x y
  rw [Real.dist_eq, Real.dist_eq, show z - D x - (z - D y) = D y - D x by ring,
    abs_sub_comm (D y)]
  exact h x y

theorem foot_exact {D : ℝ → ℝ}
    (h : ∀ x y, |D x - D y| ≤ (1/2 : ℝ) * |x-y|) (z : ℝ) :
    foot D z + D (foot D z) = z := by
  have hf := foot_contract h z
  let x := hf.fixedPoint (fun x => z - D x)
  have hx : z - D x = x := hf.fixedPoint_isFixedPt
  exact Function.invFun_eq (f := fun x => x + D x) (b := z) ⟨x, (sub_eq_iff_eq_add.mp hx).symm⟩

theorem foot_bound {D : ℝ → ℝ}
    (h : ∀ x y, |D x - D y| ≤ (1/2 : ℝ) * |x-y|) (z y : ℝ) :
    |foot D z - y| ≤ 2 * |z - (y + D y)| := by
  have hfix : Function.IsFixedPt (fun x => z - D x) (foot D z) :=
    sub_eq_iff_eq_add.mpr (foot_exact h z).symm
  have hdist : dist y (foot D z) ≤ dist y (z - D y) / (1-(1/2:ℝ)) :=
    (foot_contract h z).dist_le_of_fixedPoint y hfix
  rw [dist_comm y (foot D z), Real.dist_eq, dist_comm y (z - D y), Real.dist_eq,
    show z - D y - y = z - (y + D y) by ring] at hdist
  exact hdist.trans_eq (by ring)

theorem foot_cont {D : ℝ → ℝ → ℝ}
    (h : ∀ t x y, |D t x - D t y| ≤ (1/2 : ℝ) * |x-y|)
    (hc : ∀ x, Continuous (fun t => D t x)) :
    Continuous (fun p : ℝ × ℝ => foot (D p.1) p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  let y := foot (D p.1) p.2
  change Tendsto (fun q : ℝ × ℝ => foot (D q.1) q.2) (𝓝 p) (𝓝 y)
  rw [tendsto_iff_dist_tendsto_zero]
  have ht : Continuous (fun q : ℝ × ℝ => 2 * |q.2 - (y + D q.1 y)|) :=
    continuous_const.mul (continuous_snd.sub (continuous_const.add
      ((hc y).comp continuous_fst))).abs
  have he : y + D p.1 y = p.2 := foot_exact (h p.1) _
  have hl : Tendsto (fun q : ℝ × ℝ => 2 * |q.2 - (y + D q.1 y)|) (𝓝 p) (𝓝 0) := by
    simpa only [he, sub_self, abs_zero, mul_zero] using ht.tendsto p
  apply squeeze_zero (fun _ => dist_nonneg) _ hl
  intro q
  rw [Real.dist_eq]
  exact foot_bound (h q.1) q.2 y

end Glass.Tilt
