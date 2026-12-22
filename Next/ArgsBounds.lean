import Mathlib.Tactic.Positivity
import Next.CrossLabel

namespace Glass.Tilt

variable {M : ℝ} {F G : Labels}

theorem admissible.args_lip (h : admissible M F) (hm : 1 ≤ M) (i : Bool) (t x y : ℝ) :
    dist (localArgs F i (t,x)) (localArgs F i (t,y)) ≤ (3*M)*|x-y| := by
  have hm' := zero_le_one.trans hm
  have hh := mul_le_mul_of_nonneg_right hm (abs_nonneg (x-y))
  have hz := (h (!i) t (crossLabel F i (t,x)) (crossLabel F i (t,y))).2
  simp only [localArgs,Prod.dist_eq,Real.dist_eq,max_le_iff]
  refine ⟨?_,?_,?_⟩
  · linarith only [h.flow_lip i t x y,hh,abs_nonneg (x-y)]
  · linarith only [(h i t x y).2,hh,abs_nonneg (x-y)]
  · refine hz.trans ((mul_le_mul_of_nonneg_left (h.cross_lip i t x y) hm').trans ?_)
    rw [← mul_assoc,mul_comm M]

theorem admissible.args_distance (h : admissible M F) (k : admissible M G) (hm : 0 ≤ M)
    (i : Bool) (p : ℝ × ℝ) :
    dist (localArgs F i p) (localArgs G i p) ≤ (1+4*M) * dist F G := by
  have hδ : dist F G ≤ (1+4*M) * dist F G :=
    le_mul_of_one_le_left dist_nonneg (le_add_of_nonneg_right (by positivity))
  simp only [localArgs,Prod.dist_eq,Real.dist_eq,max_le_iff]
  refine ⟨(flow_distance F G i p).trans hδ,(labels_dist F G i p).2.trans hδ,?_⟩
  let z := (p.1,crossLabel F i p)
  let z' := (p.1,crossLabel G i p)
  have hv : |(F (!i) z).2-(F (!i) z').2| ≤ M * (4 * dist F G) :=
    (h (!i) p.1 _ _).2.trans (mul_le_mul_of_nonneg_left (h.cross_distance k i p) hm)
  refine (abs_sub_le _ (F (!i) z').2 _).trans ?_
  linarith only [hv,(labels_dist F G (!i) z').2]

end Glass.Tilt
