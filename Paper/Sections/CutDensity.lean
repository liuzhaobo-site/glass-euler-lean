import Paper.Sections.PairEnvelope
import Paper.Sections.CutWeight

/-! Pairwise integral control, allowing all groups and cut times to vary.
A positive cut weight means the two labels are in the same group. -/
noncomputable section
open Set Real Filter MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
variable {ι : Type*} [Fintype ι] {γ K V H : ℝ}

def activeMass (p : ι → ι → ℝ) (m : ι → ℝ) (i : ι) :=
  ∑ j, if 0 < p i j then m j else 0

def cutSpeedSum (γ : ℝ) (p : ℝ → ι → ι → ℝ) (m : ℝ → ι → ℝ) (t : ℝ) :=
  ∑ i, m t i * ‖deriv (fun s => shockField γ (-1) (blendMass (p s) (m t) i)) t‖

def cutGapSum (γ : ℝ) (p : ℝ → ι → ι → ℝ) (m : ℝ → ι → ℝ) (t : ℝ) :=
  ∑ i, m t i * ‖shockField γ (-1) (blendMass (p t) (m t) i) -
                 shockField γ (-1) (activeMass (p t) (m t) i)‖

theorem cut_speed_deriv (hg : 1 < γ) {p : ℝ → ι → ι → ℝ} (m : ι → ℝ) (i : ι) (t : ℝ)
    (hd : ∀ j, DifferentiableAt ℝ (fun s => p s i j) t) :
    deriv (fun s => shockField γ (-1) (blendMass (p s) m i)) t =
      (∑ j, deriv (fun s => p s i j) t * m j) •
        deriv (shockField γ (-1)) (blendMass (p t) m i) := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (hd j).hasDerivAt.mul_const (m j))
  exact (((shockField_smooth hg (-1)).differentiable (by simp) _).hasDerivAt.scomp t h).deriv

private theorem cut_row {p : ι → ι → ℝ} {m B : ι → ℝ} (i : ι)
    (hp : ∀ j, p i j ∈ Icc (0:ℝ) 1)
    (hm : ∀ j, 0 ≤ m j) (hb : ∀ j, m j ≤ B j)
    (ht : ∑ j, B j ≤ 2*V) :
    blendMass p m i ∈ Icc 0 (2*V) ∧ activeMass p m i ∈ Icc 0 (2*V) ∧
    |blendMass p m i - activeMass p m i| ≤
      ∑ j, B j * (if 0 < p i j then |p i j - 1| else 0) := by
  have ht' := (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)).trans ht
  refine ⟨⟨Finset.sum_nonneg fun j _ => mul_nonneg (hp j).1 (hm j),
    (Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (hm j) (hp j).2).trans ht'⟩,
    ⟨Finset.sum_nonneg fun j _ => by split <;> simp [hm],
      (Finset.sum_le_sum fun j _ => by split <;> simp [hm]).trans ht'⟩,?_⟩
  unfold blendMass activeMass
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases hx : 0 < p i j
  · rw [ite_eq_left hx, ite_eq_left hx,←sub_one_mul,abs_mul,abs_of_nonneg (hm j),mul_comm]
    exact mul_le_mul_of_nonneg_right (hb j) (abs_nonneg _)
  · have he := le_antisymm (not_lt.mp hx) (hp j).1
    simp [he]

theorem cut_density_bound (hg : 1 < γ) (hK : 0 ≤ K)
    (hd : ∀ y ∈ Icc (0:ℝ) 1, ‖deriv (shockField γ (-1)) y‖ ≤ K*y)
    {p : ℝ → ι → ι → ℝ} {m : ℝ → ι → ℝ} {B : ι → ℝ} {t : ℝ}
    (hp : ∀ i j, p t i j ∈ Icc (0:ℝ) 1)
    (hdp : ∀ i j, DifferentiableAt ℝ (fun s => p s i j) t)
    (hm : ∀ i, 0 ≤ m t i) (hb : ∀ i, m t i ≤ B i)
    (ht : ∑ i, B i ≤ 2*V) (hs : 2*V ≤ 1) :
    cutSpeedSum γ p m t ≤ K*(2*V)*(∑ i, ∑ j, B i*B j*|deriv (fun s => p s i j) t|) ∧
    cutGapSum γ p m t ≤ K*(2*V)*(∑ i, ∑ j, B i*B j*
      (if 0 < p t i j then |p t i j - 1| else 0)) := by
  have hB i := (hm i).trans (hb i)
  have hv := (Finset.sum_nonneg (s := Finset.univ) fun i _ => hB i).trans ht
  have h (i : ι) (r : ι → ℝ) (D : ℝ) (hn : 0 ≤ D)
      (he : D ≤ K*(2*V)*(∑ j, B j*r j)) :
      m t i * D ≤ K*(2*V)*(∑ j, B i*B j*r j) := by
    simp_rw [mul_assoc (B i),←Finset.mul_sum]
    rw [mul_left_comm]
    exact mul_le_mul (hb i) he hn (hB i)
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => h i _ _ (norm_nonneg _) ?_
    rw [cut_speed_deriv hg _ _ _ (hdp i),norm_smul,Real.norm_eq_abs,mul_comm]
    obtain ⟨hx,_,_⟩ := cut_row i (hp i) hm hb ht
    refine mul_le_mul ((hd _ ⟨hx.1,hx.2.trans hs⟩).trans
      (mul_le_mul_of_nonneg_left hx.2 hK)) ?_ (abs_nonneg _) (mul_nonneg hK hv)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul,abs_of_nonneg (hm j),mul_comm]
    exact mul_le_mul_of_nonneg_right (hb j) (abs_nonneg _)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => h i _ _ (norm_nonneg _) ?_
    obtain ⟨hx,hy,hz⟩ := cut_row i (hp i) hm hb ht
    exact (shockField_gap hg hK hd hs hx hy).trans
      (mul_le_mul_of_nonneg_left hz (mul_nonneg hK hv))

end Glass
