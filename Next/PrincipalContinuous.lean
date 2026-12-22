import Next.ColumnExpand
import Next.OrdinaryContinuous
import Next.BlendDependence

/-! §§7.2,8.4. Continuity in the prescribed initial centres and time
allows comparison at moving switching times. The densities are fixed. -/
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem principalColumn_continuous {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {ι : Type} [Fintype ι] [DecidableEq ι] {γ M : ℝ} (hg : 1 < γ)
    {A : X → ℝ → GasMatrix} (hA : Continuous (Function.uncurry A))
    (hu : ∀ x z, IsUnit (A x z)) (hz : ∀ x z, ‖A x z‖ ≤ M)
    (hi : ∀ x z, ‖(A x z)⁻¹‖ ≤ M) (ε : ℝ) {p : X → ι → ι → ℝ}
    (hp : ∀ i j, Continuous (fun x => p x i j)) (m : ι → ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ i, Integrable (f i)) (hn : ∀ i z, 0 ≤ f i z) (l : ι) :
    Continuous (fun x => principalColumn γ ε (A x) (p x) m f l) := by
  have hc (x : X) : Continuous (A x) :=
    hA.comp ((continuous_const (y := x)).prodMk continuous_id)
  have hb (i : ι) : Continuous (fun x => blendMass (p x) m i) :=
    continuous_finsetSum _ fun j _ => (hp i j).mul continuous_const
  have hs := shockField_smooth hg ε
  have ht (x : X) := principalColumn_expand hg ε (p x) m f l hf hn
    (hc x) (hu x) (hz x) (hi x)
  simp_rw [ht]
  refine (ordinaryColumn_continuous hA hu hz hi (hf l) (hs.continuous.comp (hb l))).add ?_
  exact continuous_finsetSum _ fun i _ => (continuous_const.mul (hp i l)).smul
    (ordinaryColumn_continuous hA hu hz hi (hf i)
      ((hs.continuous_deriv (by simp)).comp (hb i)))

end Glass
