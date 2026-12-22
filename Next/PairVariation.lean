import Next.EuclidMeans
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Linarith

open Set
namespace Glass

theorem acoustic_pair_bound (q v : ℝ) :
    ‖acousticPair (q,v)‖ ≤ |v+q|+|v-q| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succ,Fin.sum_univ_one]
  change q^2 + v^2 ≤ _
  rw [add_sq,sq_abs,sq_abs]
  linarith only [sq_nonneg q,sq_nonneg v,
    show 0 ≤ 2*|v+q| * |v-q| by positivity]

theorem acoustic_pair_variation (q v : ℝ → ℝ) (I : Set ℝ) :
    eVariationOn (fun y => acousticPair (q y,v y)) I ≤
    eVariationOn (fun y => v y+q y) I + eVariationOn (fun y => v y-q y) I := by
  apply iSup_le
  rintro ⟨n,⟨φ,hφ,hm⟩⟩
  refine le_trans ?_ (add_le_add
    (eVariationOn.sum_le (f := fun y => v y+q y) (n := n) hφ hm)
    (eVariationOn.sum_le (f := fun y => v y-q y) (n := n) hφ hm))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [edist_dist,dist_eq_norm,Real.norm_eq_abs,← map_sub,Prod.mk_sub_mk]
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (acoustic_pair_bound _ _).trans_eq ?_
  congr 2 <;> ring

end Glass

