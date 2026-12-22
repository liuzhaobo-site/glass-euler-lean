import Paper.Sections.CellCorrection
import Paper.Sections.CutCoordinate
import Paper.Sections.SystemControl

/-! §7.4. The actual correction in each stationary cell has zero
pressure coordinate. No lower bound on the group mass is needed. -/
noncomputable section
open MeasureTheory Set
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {L N : ℕ} {H₀ : ℝ → ℝ}

theorem group_correction_field (hg : 1 < γ) (hp : IsCutProfile H₀)
    (a : TrialBand (Fin L) .a H) (U : Path) (w t : ℝ) (l : Fin L) :
    let D := groupCorrection γ a U H₀ w t l
    D = gasGenerator γ 0 (D 2 2) (D 0 1) := by
  let Y := fun i => a.X i 0
  let p := groupWeight H₀ w Y
  let I := groupClass H₀ w Y t l
  let m := fun i => a.m i t
  let f := fun (i : I) s => blendMass (p s) m i.val
  have hf (i : I) : DifferentiableAt ℝ (f i) t := by
    have h (j) := (groupWeight_smooth hp w Y i.val j).differentiable (by simp) t
    exact (HasDerivAt.fun_sum (u := Finset.univ)
      (fun j _ => (h j).hasDerivAt.mul_const (m j))).differentiableAt
  have he := (cut_coordinate_group hg (Z := fun x => stateMatrix γ (U t x))
    (fun x => state_tri γ (U t x)) (fun (i : I) x => a.labelDensity t x i.val)
    f t hf (∑ i : I, m i.val) 0 0).1
  simp only [mul_smul_comm,smul_mul_assoc] at he
  exact he

theorem cell_correction_field (hg : 1 < γ) (hp : IsCutProfile H₀)
    (a : TrialBand (Fin L) .a H) (U : Path) (u : Fin (10*N)) (l : Fin L) (t x : ℝ) :
    let D := cellCorrection γ a U H₀ N u l t x
    D = gasGenerator γ 0 (D 2 2) (D 0 1) := by
  have he := group_correction_field hg hp a U (meshWidth 0 N) t l
  by_cases hx : x ∈ meshCell 0 N u.val
  · simp only [cellCorrection,indicator_of_mem hx]
    exact cut_coordinate_smul (a.labelDensity t x l) he
  simpa only [cellCorrection,indicator_of_notMem hx,zero_smul] using cut_coordinate_smul 0 he

end Glass
