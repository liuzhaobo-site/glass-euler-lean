import Paper.Sections.GroupPartial

/-! Other families and independent labels are collected in B. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ V : ℝ}

theorem full_d (hg : 1 < γ) (Z B : ℝ → GasMatrix) (φ : ℝ → ℝ) (m : ℝ)
    (hm : m ∈ Icc 0 (2*V)) (hi : Integrable φ) (hn : ∀ x, 0 ≤ φ x)
    (hu : (∫ x, φ x) = 1) :
    MassColumn γ V Z (-1) 0 (-1) (-deriv (jump γ) m) (-deriv (jump γ) m)
      (fullColumn Z (fun u x => (u * φ x) • shockField γ 1 u + B x) m) := by
  let p := fun i j : Unit => if i = j then (1:ℝ) else 0
  have he : (fun (u x : ℝ) => (u * φ x) • shockField γ 1 u + B x) =
      (fun u x => blendField γ 1 p (fun _ => φ) (Function.update (fun _ => m) () u) x + B x) := by
    funext u x
    simp [blendField,blendMass,p]
  rw [he,full_principal hg]
  exact MassColumn.d (fun _ : Unit => m) (fun _ => φ) () (fun _ => hm.1)
    (by simpa using hm.2) (fun _ => hi) (fun _ => hn) (fun _ => hu)

theorem full_ordinary (Z B : ℝ → GasMatrix) (φ : ℝ → ℝ) (R : GasMatrix) (m : ℝ) :
    fullColumn Z (fun u x => (u * φ x) • R + B x) m = ordinaryColumn Z φ R := by
  rw [← ordinary_partial Z φ R m,fullColumn]
  congr 1
  funext x
  have h := ((hasDerivAt_id' m).mul_const (φ x)).smul_const R
  rw [(h.add_const (B x)).deriv,h.deriv]

end Glass
