import Next.SlabProfile
import Paper.Sections.FrontBudget

open Set MeasureTheory
namespace Glass

private theorem slab_state_tail {γ : ℝ} {b : SlabData} {t : ℝ}
    (ht : Monotone (slabPos b t)) (z : ℝ) :
    (∑ i : Fin b.m, if slabPos b t i ≤ z then
      slabState γ b (i.val+1) - slabState γ b i.val else 0) =
    slabProfile γ b t z - slabState γ b 0 := by
  ext j
  let D : State →L[ℝ] ℝ := EuclideanSpace.proj j
  change D (∑ i : Fin b.m, if slabPos b t i ≤ z then
    slabState γ b (i.val+1) - slabState γ b i.val else 0) =
    D (slabProfile γ b t z - slabState γ b 0)
  simp only [map_sum,apply_ite D,map_sub,map_zero]
  exact tail_reconstruction (slabPos b t) (fun k => D (slabState γ b k)) ht z

private theorem step_shift (w : State) (L l r a s : ℝ) :
    l1 L (fun z => if a+s*r ≤ z then w else 0) (fun z => if a+s*l ≤ z then w else 0) ≤
      ‖w‖ * |s| * |r-l| := by
  let u := min l r
  let T := max l r - u
  have hl : l-u ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr (min_le_left _ _), sub_le_sub (le_max_left _ _) le_rfl⟩
  have hr : r-u ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr (min_le_right _ _), sub_le_sub (le_max_right _ _) le_rfl⟩
  have h := front_lip L T s (a+s*u) 0 w _ hl _ hr
  unfold frontPath at h
  have he (t : ℝ) : a+s*u+s*(t-u) = a+s*t := by ring
  rw [mul_comm ‖w‖]
  simpa only [he,lt_iff_not_ge,ite_not,zero_sub,norm_neg,
    sub_sub_sub_cancel_right] using h

/-- Ordered endpoints suffice for the time increment bound, even if
several fronts occupy the same position at either end of the slab. -/
theorem slab_shift {γ L l r : ℝ} {b : SlabData}
    (hl : Monotone (slabPos b l)) (hr : Monotone (slabPos b r))
    (hi : Integrable (slabProfile γ b l) (dx L))
    (hj : Integrable (slabProfile γ b r) (dx L)) :
    l1 L (slabProfile γ b r) (slabProfile γ b l) ≤
      ∑ i : Fin b.m, ‖slabState γ b (i.val+1) - slabState γ b i.val‖ * |b.s i| * |r-l| := by
  let w := fun i : Fin b.m => slabState γ b (i.val+1) - slabState γ b i.val
  let G := fun t i z => if slabPos b t i ≤ z then w i else 0
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have hG (t : ℝ) (i : Fin b.m) : Integrable (G t i) (dx L) :=
    (integrable_const (w i)).indicator (measurableSet_Ici (a := slabPos b t i))
  have hI (i) (_ : i ∈ Finset.univ) : Integrable (fun z => ‖G r i z - G l i z‖) (dx L) :=
    ((hG r i).sub (hG l i)).norm
  have h (z : ℝ) : ‖slabProfile γ b r z - slabProfile γ b l z‖ ≤
      ∑ i, ‖G r i z - G l i z‖ := by
    have he : (∑ i, (G r i z - G l i z)) = slabProfile γ b r z - slabProfile γ b l z := by
      rw [Finset.sum_sub_distrib]
      exact (congrArg₂ (· - ·) (slab_state_tail (γ := γ) hr z)
        (slab_state_tail (γ := γ) hl z)).trans (sub_sub_sub_cancel_right _ _ _)
    rw [← he]
    exact norm_sum_le _ _
  refine (integral_mono (hj.sub hi).norm (integrable_finsetSum _ hI) h).trans ?_
  rw [integral_finsetSum _ hI]
  exact Finset.sum_le_sum fun i _ => step_shift (w i) L l r (b.a i) (b.s i)

end Glass
