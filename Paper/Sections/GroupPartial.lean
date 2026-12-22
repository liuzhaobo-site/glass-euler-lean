import Paper.Sections.MassColumns
import Paper.Sections.GroupCut

/-! Restrict the full mass derivative to the current positive-weight class.
Here both the class and the transition coefficients are frozen. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} {γ w t V : ℝ} {H₀ : ℝ → ℝ} {Y : Fin N → ℝ} {a : Fin N}

theorem group_partial (hc : IsCutProfile H₀) (hw : 0 < w)
    (m : Fin N → ℝ) (φ : Fin N → ℝ → ℝ) (l : groupClass H₀ w Y t a) (x : ℝ) :
    blendColumn γ (-1) (groupWeight H₀ w Y t) φ m l.val x =
    blendColumn γ (-1) (classWeight H₀ w Y t a t) (fun j => φ j.val) (fun j => m j.val) l x := by
  let p := groupWeight H₀ w Y t
  let F := fun i => (m i * φ i x * p i l.val) • deriv (shockField γ (-1)) (blendMass p m i)
  let I := Finset.univ.filter (fun i => 0 < p a i)
  have hI (j) : j ∈ I ↔ 0 < groupWeight H₀ w Y t a j := by simp [I,p]
  have hz : ∀ i ∈ Finset.univ, i ∉ I → F i = 0 := by
    intro i _ hi
    have hn : ¬ 0 < groupWeight H₀ w Y t i l.val := by
      intro h
      have he := group_equivalence hc hw Y t
      exact hi ((hI i).mpr (he.trans l.property (he.symm h)))
    simp [F,p,(group_cross_zero hc hw hn).1]
  unfold blendColumn
  rw [group_blend hc hw m l]
  congr 1
  have eh : (∑ i, F i) = ∑ i : groupClass H₀ w Y t a, F i.val :=
    (Finset.sum_subset I.subset_univ hz).symm.trans (Finset.sum_subtype I hI F)
  refine eh.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [F,p]
  rw [group_blend hc hw m i]

def fullColumn (Z : ℝ → GasMatrix) (T : ℝ → ℝ → GasMatrix) (m : ℝ) :=
  ∫ x, Z x * deriv (fun u => T u x) m * (Z x)⁻¹

theorem full_principal {ι : Type} [Fintype ι] [DecidableEq ι] (hg : 1 < γ)
    (ε : ℝ) (Z B : ℝ → GasMatrix) (p : ι → ι → ℝ) (m : ι → ℝ)
    (φ : ι → ℝ → ℝ) (l : ι) :
    fullColumn Z (fun u x => blendField γ ε p φ (Function.update m l u) x + B x) (m l) =
      principalColumn γ ε Z p m φ l := by
  unfold fullColumn principalColumn
  congr 1
  funext x
  have h := blendField_partial hg ε p φ m l x
  rw [(h.add_const (B x)).deriv,h.deriv]

theorem group_mass_column (hg : 1 < γ) (hc : IsCutProfile H₀) (hw : 0 < w)
    (Z B : ℝ → GasMatrix) (Y m : Fin N → ℝ) (t : ℝ) (a : Fin N) (φ : Fin N → ℝ → ℝ)
    (hm : ∀ i, 0 ≤ m i) (ht : ∑ i, m i ≤ 2*V)
    (hi : ∀ i, Integrable (φ i)) (hn : ∀ i x, 0 ≤ φ i x) (hu : ∀ i, (∫ x, φ i x) = 1) :
    let p := groupWeight H₀ w Y t
    MassColumn γ V Z 1 0 (-1) 0 (4*shockCoeff γ*(activeMass p m a)^2)
      (fullColumn Z (fun u x => blendField γ (-1) p φ (Function.update m a u) x + B x) (m a)) := by
  intro p
  let I := groupClass H₀ w Y t a
  let l : I := ⟨a,(group_equivalence hc hw Y t).refl a⟩
  have hp (i j : I) : classWeight H₀ w Y t a t i j ∈ Icc (0:ℝ) 1 := by
    by_cases he : i.val = j.val
    · simp [classWeight, groupWeight, cutArray, he]
    simp only [classWeight, groupWeight, cutArray, ite_eq_right he]
    exact cutWeight_range hc w _ t
  have he : principalColumn γ (-1) Z p m φ a =
      principalColumn γ (-1) Z (classWeight H₀ w Y t a t) (fun j => m j.val)
        (fun j => φ j.val) l := by
    unfold principalColumn
    congr 1
    funext x
    rw [(blendField_partial hg _ _ _ _ _ _).deriv,(blendField_partial hg _ _ _ _ _ _).deriv,
      group_partial (γ := γ) hc hw m φ l x]
  rw [full_principal hg,he,show activeMass p m a = _ from group_class_mass H₀ w Y m t a]
  refine MassColumn.a _ _ _ l hp (fun i => hm i.val) ?_
    (fun i => hi i.val) (fun i => hn i.val) (fun i => hu i.val)
  rw [← group_class_mass]
  exact (group_class_mass_le H₀ w Y t a hm).trans ht

end Glass
