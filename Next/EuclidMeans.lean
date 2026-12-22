import Paper.Sections.Interpolate
import Paper.Defs.Euler

/-! §6.2. Use the Euclidean norm of the acoustic mean jumps while retaining
the two incoming coordinates for the fixed-speed transmission formulas. -/
noncomputable section
namespace Glass

def acousticPair : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => !₂[w.1,w.2]
      map_add' := by
        intro u v
        ext i
        fin_cases i <;> rfl
      map_smul' := by
        intro a u
        ext i
        fin_cases i <;> rfl }

theorem acousticPair_le (w : ℝ × ℝ) : ‖w‖ ≤ ‖acousticPair w‖ := by
  rw [Prod.norm_def]
  exact max_le (PiLp.norm_apply_le (acousticPair w) 0) (PiLp.norm_apply_le (acousticPair w) 1)

theorem acousticPair_interp {n : ℕ} (u : Fin (n+1) → ℝ × ℝ) (x : ℝ) :
    deriv (middleInterp (fun i => acousticPair (u i))) x =
      acousticPair (deriv (middleInterp u) x) := by
  have h : middleInterp (fun i => acousticPair (u i)) = acousticPair ∘ middleInterp u := by
    funext y
    simp only [Function.comp_apply,middleInterp,meanJumps,map_add,map_sum,map_smul,map_sub]
  rw [h]
  exact (acousticPair.hasFDerivAt.comp_hasDerivAt x
    ((middleInterp_smooth u).differentiable (by simp) x).hasDerivAt).deriv

end Glass
