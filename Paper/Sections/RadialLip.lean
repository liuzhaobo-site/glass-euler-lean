import Paper.Sections.Match
import Paper.Sections.ProjectionLip
import Paper.Sections.ScaleTarget

/-! Joint dependence of the §6 radial retraction, including the zero radius.
The finite sums preserve the constants in the blockwise ℓ¹ metric. -/
namespace Glass
open scoped NNReal
variable {n : ℕ} {r s : ℝ}

theorem radial_eq_clipBall (hr : 0 ≤ r) (x : Strengths n) :
    radial r x = clipBall r x := by
  rw [clipBall,max_eq_left hr,radial]

theorem radial_lipschitz (hr : 0 ≤ r) (hs : 0 ≤ s) (x y : Strengths n) :
    ‖radial r x - radial s y‖ ≤ 2*‖x-y‖ + |r-s| := by
  rw [radial_eq_clipBall hr,radial_eq_clipBall hs]
  exact clipBall_lipschitz r s x y

theorem radial_lipschitzOnWith :
    LipschitzOnWith 3 (fun z : ℝ × Strengths n => radial z.1 z.2) {z | 0 ≤ z.1} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm,Prod.dist_eq,Real.dist_eq,dist_eq_norm]
  apply (radial_lipschitz hx hy x.2 y.2).trans
  norm_num
  linarith only [le_max_left |x.1-y.1| ‖x.2-y.2‖,le_max_right |x.1-y.1| ‖x.2-y.2‖]

theorem radial_blocks_lipschitz {ι : Type*} (I : Finset ι) {N : ι → ℕ} {r s : ι → ℝ}
    (hr : ∀ i ∈ I, 0 ≤ r i) (hs : ∀ i ∈ I, 0 ≤ s i)
    (x y : ∀ i, Strengths (N i)) :
    ∑ i ∈ I, ‖radial (r i) (x i) - radial (s i) (y i)‖ ≤
      2*(∑ i ∈ I, ‖x i-y i‖) + ∑ i ∈ I, |r i-s i| := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi => radial_lipschitz (hr i hi) (hs i hi) (x i) (y i)

theorem radial_sum_lipschitz {ι : Type*} (I : Finset ι) {r s : ι → ℝ}
    (hr : ∀ i ∈ I, 0 ≤ r i) (hs : ∀ i ∈ I, 0 ≤ s i) (x y : ι → Strengths n) :
    ‖(∑ i ∈ I, radial (r i) (x i)) - ∑ i ∈ I, radial (s i) (y i)‖ ≤
      2*(∑ i ∈ I, ‖x i-y i‖) + ∑ i ∈ I, |r i-s i| := by
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (radial_blocks_lipschitz I (N := fun _ => n) hr hs x y)

/-- On nonnegative cell data, the rescaling in §9.2 is Lipschitz for
each fixed nonnegative mass. At zero the target is identically zero. -/
theorem scaledTarget_lipschitz {M : ℝ} (hM : 0 ≤ M) {W W' : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ W i) (hw' : ∀ i, 0 ≤ W' i) :
    ∑ i, |scaledTarget W M i - scaledTarget W' M i| ≤
      2/M * ∑ i, |W i-W' i| := by
  rcases hM.eq_or_lt with hM|hM
  · subst M
    simp [scaledTarget]
  let x : Strengths n := WithLp.toLp 1 (fun i => W i/M)
  let y : Strengths n := WithLp.toLp 1 (fun i => W' i/M)
  have h := radial_lipschitz hM.le hM.le x y
  unfold x y at h
  rw [← scaledTarget_eq_radial hM hw,← scaledTarget_eq_radial hM hw',
    sub_self,abs_zero,add_zero,strengths_norm,strengths_norm] at h
  change (∑ i, |scaledTarget W M i - scaledTarget W' M i|) ≤
    2 * (∑ i, |W i/M - W' i/M|) at h
  apply h.trans_eq
  simp_rw [← sub_div,abs_div,abs_of_pos hM]
  rw [← Finset.sum_div]
  ring

end Glass
