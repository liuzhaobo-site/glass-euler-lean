import Paper.Sections.CellCost
import Paper.Sections.GapOrder

/-! The bump in (9.2) is evaluated at the left member, so continuity
of the unordered gaps alone does not justify continuity under relabelling.
Use the smaller current position and sum the symmetric expression twice. -/
noncomputable section
open Set Finset
namespace Glass

variable {ι T : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

def meshPair (H₀ φ : ℝ → ℝ) (w y t : ℝ) (Z m X : ι → ℝ) (i j : ι) :=
  m i*m j * |deriv (fun s => cutArray H₀ w (orderFreeGap Z) s i j) t| *
    φ ((min (X i) (X j)-y)/w)

def meshDensity (H₀ φ : ℝ → ℝ) (w y t : ℝ) (Z m X : ι → ℝ) :=
  (∑ i, ∑ j, meshPair H₀ φ w y t Z m X i j)/2

theorem meshPair_symm (H₀ φ : ℝ → ℝ) (w y t : ℝ) (Z m X : ι → ℝ) (i j : ι) :
    meshPair H₀ φ w y t Z m X i j = meshPair H₀ φ w y t Z m X j i := by
  unfold meshPair
  rw [mul_comm (m i),min_comm]
  simp only [cutArray,orderFreeGap_symm Z i j,eq_comm (a := i) (b := j)]

theorem meshPair_diag (H₀ φ : ℝ → ℝ) (w y t : ℝ) (Z m X : ι → ℝ) (i : ι) :
    meshPair H₀ φ w y t Z m X i i = 0 := by
  simp [meshPair,cutArray]

private theorem half_sum {f : Fin N → Fin N → ℝ} (hs : ∀ i j, f i j = f j i)
    (hd : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j)/2 = ∑ i, ∑ j, if i < j then f i j else 0 := by
  let a := fun i j => if i < j then f i j else 0
  have he (i j) : f i j = a i j + a j i := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [a,h,not_lt.mpr h.le]
    · simp [a,hd]
    · simp [a,h,not_lt.mpr h.le,hs i j]
  conv_lhs => arg 1; arg 2; ext i; arg 2; ext j; rw [he]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j => a j i)]
  change _ = ∑ i, ∑ j, a i j
  ring

theorem meshDensity_sorted {H₀ : ℝ → ℝ} (hc : IsCutProfile H₀) (φ : ℝ → ℝ)
    {w : ℝ} (hw : 0 < w) (y t : ℝ) (Z m X : ι → ℝ) (e : Fin N ≃ ι)
    (hz : Monotone (Z ∘ e))
    (hr : ∀ i j, 0 < groupWeight H₀ w (Z ∘ e) t i j →
      X (e j) - X (e i) = Z (e j) - Z (e i)) :
    meshDensity H₀ φ w y t Z m X =
      cellCostDensity (fun _ : Unit => fun _ => m ∘ e) (fun _ _ => X ∘ e)
        (fun _ => groupWeight H₀ w (Z ∘ e)) φ y w () t := by
  let f := meshPair H₀ φ w y t Z m X
  have eq : meshDensity H₀ φ w y t Z m X = (∑ i, ∑ j, f (e i) (e j))/2 := by
    unfold meshDensity
    simp_rw [Equiv.sum_comp e]
    exact congrArg (· / (2:ℝ)) (Equiv.sum_comp e (fun i => ∑ j, f i j)).symm
  rw [eq,half_sum (f := fun i j => f (e i) (e j))
    (fun i j => meshPair_symm _ _ _ _ _ _ _ _ _ _) (fun i => meshPair_diag _ _ _ _ _ _ _ _ _)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · simp only [ite_eq_left h,f,meshPair,Function.comp_apply,
      orderFreeWeight_eq_groupWeight H₀ w _ Z e hz]
    by_cases ha : 0 < groupWeight H₀ w (Z ∘ e) t i j
    · have hle : Z (e i) ≤ Z (e j) := hz h.le
      rw [min_eq_left (by linarith [hr i j ha] : X (e i) ≤ X (e j))]
    · simp only [(group_cross_zero hc hw ha).2,abs_zero,mul_zero,zero_mul]
  simp [h]

theorem meshDensity_continuous {ι : Type*} [Fintype ι] [TopologicalSpace T] [LinearOrder ι] {H₀ φ : ℝ → ℝ}
    (hc : IsCutProfile H₀) (hf : IsLeafKernel φ) (w y H : ℝ)
    (Z : T → ι → ℝ) (m X : T → ℝ → ι → ℝ)
    (hz : Continuous Z)
    (hm : ∀ i, ContinuousOn (fun z : T × ℝ => m z.1 z.2 i) (univ ×ˢ Icc 0 H))
    (hx : ∀ i, ContinuousOn (fun z : T × ℝ => X z.1 z.2 i) (univ ×ˢ Icc 0 H)) :
    ContinuousOn (fun z : T × ℝ => meshDensity H₀ φ w y z.2 (Z z.1)
      (m z.1 z.2) (X z.1 z.2)) (univ ×ˢ Icc 0 H) := by
  have hd := cut_deriv_joint (g := fun z => orderFreeGap (Z z)) hc
    (fun i j => (orderFreeGap_continuous i j).comp hz) w
  unfold meshDensity meshPair
  apply ContinuousOn.div_const
  refine continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ (fun j _ => ?_))
  exact (((hm i).mul (hm j)).mul (hd i j).continuousOn.abs).mul
    (hf.smooth.continuous.comp_continuousOn
      ((((hx i).inf (hx j)).sub continuousOn_const).div_const _))

end Glass

