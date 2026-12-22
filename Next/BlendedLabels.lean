import Next.GeneratorRegular
import Next.MatrixBounds

/-! §§7.2, 8.4. Clip signed balances to form the masses of a labelled
subfamily. Injectivity ensures the mass budget counts each label once. -/
open Set
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} [Fintype ι] {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]

theorem clipped_bound (v : SliceState L κ ν) (hv : positiveTotal v.2.1 ≤ 1)
    (j : Labels (Fin L) κ ν) : max (v.2.1 j) 0 ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _, (Finset.single_le_sum (f := fun i => max (v.2.1 i) 0)
    (fun _ _ => le_max_right _ _) (Finset.mem_univ j)).trans hv⟩

theorem clipped_dist (v u : SliceState L κ ν) (j : Labels (Fin L) κ ν) :
    |max (v.2.1 j) 0 - max (u.2.1 j) 0| ≤ dist v u := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist v.2.1 u.2.1 j).trans
    ((show dist v.2.1 u.2.1 ≤ dist v.2 u.2 from le_max_left _ _).trans (le_max_right _ _))

theorem blended_bounds {p : ι → ι → ℝ} (hp : ∀ i j, p i j ∈ Icc (0:ℝ) 1)
    {f : ι → Labels (Fin L) κ ν} (hf : Function.Injective f)
    (v : SliceState L κ ν) (hv : positiveTotal v.2.1 ≤ 1) (i : ι) :
    blendMass p (fun j => max (v.2.1 (f j)) 0) i ∈ Icc (0:ℝ) 1 := by
  have hs : (∑ j, max (v.2.1 (f j)) 0) ≤ positiveTotal v.2.1 := by
    unfold positiveTotal
    apply Finset.sum_le_sum_of_injOn f hf.injOn (Finset.subset_univ _)
    · exact fun _ _ => le_rfl
    exact fun _ _ _ => le_max_right _ _
  exact Icc_subset_Icc_right (hs.trans hv) (blendMass_bounds hp (fun _ => le_max_right _ _) i)

/-- The distance estimate holds without any mass constraint. -/
theorem blended_dist {p : ι → ι → ℝ} (hp : ∀ i j, p i j ∈ Icc (0:ℝ) 1)
    {f : ι → Labels (Fin L) κ ν} (_hf : Function.Injective f)
    (v u : SliceState L κ ν) (i : ι) :
    |blendMass p (fun j => max (v.2.1 (f j)) 0) i -
      blendMass p (fun j => max (u.2.1 (f j)) 0) i| ≤ (Fintype.card ι : ℝ) * dist v u := by
  refine (blendMass_sub_le hp _ _ i).trans ?_
  exact (Finset.sum_le_sum fun j _ => clipped_dist v u (f j)).trans_eq (by simp)

end Glass.LeafTable
