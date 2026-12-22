import Next.SlicePairs
import Paper.Sections.ProjectionLip

/-! §§7.3, 8.4. Estimates for the entire right-hand side of the
middle row of (7.6), including zero radius and arbitrary correction. -/
open scoped Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology

theorem clipTarget_lip (T U T' U' : GasMatrix) :
    ‖(T - clipBall (‖T‖/2) U) - (T' - clipBall (‖T'‖/2) U')‖ ≤
      2*‖T-T'‖ + 2*‖U-U'‖ := by
  rw [sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ((add_le_add le_rfl (clipBall_half_norm T T' U U')).trans ?_)
  linarith only [norm_nonneg (T-T')]

theorem clipTarget_bound (T U : GasMatrix) :
    ‖T - clipBall (‖T‖/2) U‖ ≤ 2*‖T‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [clipBall_norm,max_eq_left (by positivity : 0 ≤ ‖T‖/2)]
  exact (add_le_add le_rfl (min_le_left _ _)).trans (by linarith only [norm_nonneg T])

theorem clipTarget_continuous :
    Continuous (fun z : GasMatrix × GasMatrix => z.1 - clipBall (‖z.1‖/2) z.2) :=
  continuous_fst.sub ((clipBall_continuous (E := GasMatrix)).comp
    ((continuous_fst.norm.div_const 2).prodMk continuous_snd))

end Glass.LeafTable
