import Next.SlicePairs
import Paper.Sections.CellCost
import Paper.Sections.CutDensity

/-! §§7.2–7.3. Differentiate the grouping weights in time with initial
centres and current masses fixed. The bound is uniform in the label count. -/
noncomputable section
open Real
open scoped Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {L : ℕ} {H₀ : ℝ → ℝ} {γ w : ℝ}

abbrev groupDerivative (H₀ : ℝ → ℝ) (w : ℝ) (Z : Fin L → ℝ) (t : ℝ) (i j : Fin L) :=
  deriv (fun s => groupWeight H₀ w Z s i j) t

theorem groupDerivative_continuous (hc : IsCutProfile H₀) (w : ℝ) (i j : Fin L) :
    Continuous (fun z : (Fin L → ℝ) × ℝ => groupDerivative H₀ w z.1 z.2 i j) :=
  cut_deriv_joint (g := orderedGap) hc orderedGap_continuous w i j

theorem groupDerivative_bound (hc : IsCutProfile H₀) (hw : 0 < w) :
    ∃ K : ℝ, 0 < K ∧ ∀ {L : ℕ} (Z : Fin L → ℝ) (t : ℝ) (i j : Fin L),
      |groupDerivative H₀ w Z t i j| ≤ K := by
  obtain ⟨K,hK,hb⟩ := cutWeight_bounds hc
  refine ⟨K / √w,by positivity,?_⟩
  intro L Z t i j
  by_cases he : i = j
  · simp only [groupDerivative,groupWeight,cutArray,ite_eq_left he,deriv_const',abs_zero]
    positivity
  simp only [groupDerivative,groupWeight,cutArray,ite_eq_right he]
  exact (hb w hw (orderedGap Z i j)).1 t

theorem group_shock_deriv (hg : 1 < γ) (hc : IsCutProfile H₀) (w : ℝ)
    (Z m : Fin L → ℝ) (i : Fin L) (t : ℝ) :
    deriv (fun s => shockField γ (-1) (blendMass (groupWeight H₀ w Z s) m i)) t =
      (∑ j, groupDerivative H₀ w Z t i j * m j) •
        deriv (shockField γ (-1)) (blendMass (groupWeight H₀ w Z t) m i) :=
  cut_speed_deriv hg (p := groupWeight H₀ w Z) m i t
    (fun j => (groupWeight_smooth hc w Z i j).differentiable (by simp) t)

end Glass.LeafTable
