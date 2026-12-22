import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! §6.2. Two families of characteristic increments and transported values.
The norm is uniform on the whole label line and on the clipped time axis. -/
open Set
open scoped NNReal
namespace Glass.Tilt

abbrev Labels := Bool → BoundedContinuousFunction (ℝ × ℝ) (ℝ × ℝ)

def admissible (M : ℝ) (F : Labels) : Prop :=
  ∀ (i : Bool) (t x y : ℝ),
    |(F i (t,x)).1-(F i (t,y)).1| ≤ (1/2 : ℝ)*|x-y| ∧
    |(F i (t,x)).2-(F i (t,y)).2| ≤ M*|x-y|

theorem labels_closed (M : ℝ) : IsClosed {F | admissible M F} := by
  simp only [admissible, ofPred_forall]
  refine isClosed_iInter (fun i => isClosed_iInter (fun t =>
    isClosed_iInter (fun x => isClosed_iInter (fun y => ?_))))
  have ev (z : ℝ) : Continuous (fun F : Labels => F i (t,z)) :=
    (continuous_eval_const _).comp (continuous_apply i)
  rw [ofPred_and]
  exact (isClosed_le ((ev x).fst.sub (ev y).fst).abs continuous_const).inter
    (isClosed_le ((ev x).snd.sub (ev y).snd).abs continuous_const)

theorem labels_dist (F G : Labels) (i : Bool) (z : ℝ × ℝ) :
    |(F i z).1 - (G i z).1| ≤ dist F G ∧ |(F i z).2 - (G i z).2| ≤ dist F G := by
  have h : dist (F i z) (G i z) ≤ dist F G :=
    (BoundedContinuousFunction.dist_coe_le_dist z).trans (dist_le_pi_dist F G i)
  simpa only [Prod.dist_eq,Real.dist_eq,max_le_iff] using h

theorem labels_fixed {s : Set Labels} (hs : IsClosed s) (hne : s.Nonempty)
    (P : s → Labels) (hm : ∀ x, P x ∈ s)
    (hc : ∀ x y i z, dist (P x i z) (P y i z) ≤ 1/2 * dist (x : Labels) (y : Labels)) :
    ∃ x : s, P x = x.val := by
  letI : CompleteSpace s := hs.completeSpace_coe
  letI : Nonempty s := hne.to_subtype
  let Φ : s → s := fun x => ⟨P x,hm x⟩
  have h : ContractingWith (1/2 : ℝ≥0) Φ := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    rw [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    change dist (P x) (P y) ≤ 1/2 * dist (x : Labels) (y : Labels)
    have h₀ := mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
      (dist_nonneg (x := x.val) (y := y.val))
    exact (dist_pi_le_iff h₀).mpr fun i =>
      (BoundedContinuousFunction.dist_le h₀).mpr (hc x y i)
  exact ⟨h.fixedPoint Φ,congrArg Subtype.val h.fixedPoint_isFixedPt⟩

end Glass.Tilt
