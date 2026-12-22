import Paper.Sections.MeshRows

/-! The density of a column is taken before spatial integration. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]


def baseDensity (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ)
    (S : Finset κ) (t : ℝ) : Labels (Fin L) κ ν → ℝ → GasMatrix :=
  Sum.elim (Sum.elim
    (blendColumn γ (-1) (groupWeight H₀ (meshWidth 0 N) (fun i => F.a.X i 0) t)
      (fun l x => F.a.φ l (x-F.a.X l t)) (fun l => F.a.m l t))
    (fun i => if i ∈ S then
      blendColumn γ 1 (fun i j => if i = j then 1 else 0)
        (fun j x => F.d.φ j (x-F.d.X j t)) (fun j => F.d.m j t) i
      else fun x => F.d.φ i (x-F.d.X i t) • gasGenerator γ (-1) 0 (-1)))
    (fun k x => F.k.φ k (x-F.k.X k t) • gasGenerator γ 0 (-1) 0)

def spatialColumn (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ)
    (S : Finset κ) (t : ℝ) (e : Labels (Fin L) κ ν) (x : ℝ) :=
  let Z := stateMatrix γ (F.U t x)
  Z * baseDensity γ F H₀ S t e x * Z⁻¹

theorem spatial_integral (hg : 1 < γ) (F : MeshRun (Fin L) κ ν N n H)
    (H₀ : ℝ → ℝ) (S : Finset κ) (t : ℝ) (e : Labels (Fin L) κ ν) :
    (∫ x, spatialColumn γ F H₀ S t e x) = meshColumns γ F H₀ S t e := by
  rcases e with (l|i)|k
  · simp only [spatialColumn,baseDensity,meshColumns,Sum.elim_inl,principalColumn,
      (blendField_partial hg _ _ _ _ _ _).deriv]
  · by_cases hi : i ∈ S
    · simp only [spatialColumn,baseDensity,meshColumns,Sum.elim_inl,Sum.elim_inr,hi,ite_true,
        principalColumn,(blendField_partial hg _ _ _ _ _ _).deriv]
    · simp only [spatialColumn,baseDensity,meshColumns,Sum.elim_inl,Sum.elim_inr,hi,ite_false,
        ordinaryColumn]
  · rfl

end Glass
