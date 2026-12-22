import Paper.Sections.GeneratorBound
import Paper.Sections.Blend

/-! §8, (8.6). One group at a fixed instant. The masses are frozen
when differentiating the mixing weights. No mass is divided out. -/
noncomputable section
open Set
open scoped Matrix.Norms.Operator
namespace Glass
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {V : ℝ → GasMatrix} {K M t : ℝ} {m : ι → ℝ}

private theorem cut_pairs (f : ι → ι → ℝ)
    (hs : ∀ i j, f i j = f j i) (hz : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = 2 * ∑ i, ∑ j, if i < j then f i j else 0 := by
  let u := fun i j => if i < j then f i j else 0
  have h (i j : ι) : f i j = u i j + u j i := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [u,h,not_lt.mpr h.le]
    · simp [u,hz]
    · simp [u,h,not_lt.mpr h.le,hs i j]
  calc
    _ = ∑ i, ∑ j, (u i j + u j i) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j
    _ = (∑ i, ∑ j, u i j) + (∑ i, ∑ j, u j i) := by
      simp only [Finset.sum_add_distrib]
    _ = _ := by rw [Finset.sum_comm (f := fun i j => u j i),two_mul]

private theorem cut_sum (hm : ∀ i, 0 ≤ m i) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (f : ι → ι → ℝ) (hs : ∀ i j, f i j = f j i) (hz : ∀ i, f i i = 0)
    (A : ι → ℝ) (ha : ∀ i, A i ≤ K*M*|∑ j, f i j * m j|) :
    (∑ i, m i * A i) ≤
      2*K*M*(∑ i, ∑ j, if i < j then m i*m j*|f i j| else 0) := by
  have h (i : ι) : |∑ j, f i j * m j| ≤ ∑ j, |f i j| * m j := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun j _ => by rw [abs_mul,abs_of_nonneg (hm j)]
  calc
    _ ≤ ∑ i, m i * (K*M*(∑ j, |f i j| * m j)) := by
      refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hm i))
      exact (ha i).trans (mul_le_mul_of_nonneg_left (h i) (mul_nonneg hK hM))
    _ = K*M*(∑ i, ∑ j, m i*m j*|f i j|) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [cut_pairs (fun i j => m i*m j*|f i j|)
        (fun i j => by rw [hs i j,mul_comm (m i)]) (fun i => by simp [hz])]
      ring

omit [LinearOrder ι] in
theorem cut_field_deriv (hv : ∀ y ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ V y)
    (hm : ∀ i, 0 ≤ m i) (ht : ∑ i, m i ≤ 1) {p : ℝ → ι → ι → ℝ}
    (hp : ∀ i j, p t i j ∈ Icc (0:ℝ) 1)
    (hd : ∀ i j, DifferentiableAt ℝ (fun s => p s i j) t) (i : ι) :
    HasDerivAt (fun s => V (blendMass (p s) m i))
      ((∑ j, deriv (fun s => p s i j) t * m j) • deriv V (blendMass (p t) m i)) t := by
  have hi := blendMass_bounds hp hm i
  have hb : HasDerivAt (fun s => blendMass (p s) m i)
      (∑ j, deriv (fun s => p s i j) t * m j) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hd i j).hasDerivAt.mul_const (m j)
  exact (hv _ ⟨hi.1,hi.2.trans ht⟩).hasDerivAt.scomp t hb

theorem cut_rate (hK : 0 ≤ K) (hv : ∀ y ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ V y)
    (hV : ∀ y ∈ Icc (0:ℝ) 1, ‖deriv V y‖ ≤ K*y)
    (hm : ∀ i, 0 ≤ m i) (ht : ∑ i, m i = M) (hM : M ≤ 1)
    {p : ℝ → ι → ι → ℝ} (hp : ∀ i j, p t i j ∈ Icc (0:ℝ) 1)
    (hs : ∀ s i j, p s i j = p s j i) (hz : ∀ s i, p s i i = 1)
    (hd : ∀ i j, DifferentiableAt ℝ (fun s => p s i j) t) :
    (∑ i, m i * ‖deriv (fun s => V (blendMass (p s) m i)) t‖) ≤
      2*K*M*(∑ i, ∑ j, if i < j then m i*m j*|deriv (fun s => p s i j) t| else 0) := by
  have h₀ : 0 ≤ M := (Finset.sum_nonneg fun i _ => hm i).trans_eq ht
  refine cut_sum hm hK h₀ (fun i j => deriv (fun s => p s i j) t)
    (fun i j => by simp_rw [hs _ i j]) (fun i => by simp [hz]) _ ?_
  intro i
  have hi := blendMass_bounds hp hm i
  have h := hi.2.trans_eq ht
  rw [(cut_field_deriv hv hm (ht.trans_le hM) hp hd i).deriv,norm_smul,Real.norm_eq_abs,
    mul_comm (K*M)]
  exact mul_le_mul_of_nonneg_left
    ((hV _ ⟨hi.1,h.trans hM⟩).trans (mul_le_mul_of_nonneg_left h hK)) (abs_nonneg _)

theorem cut_gap (hK : 0 ≤ K) (hv : ∀ y ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ V y)
    (hV : ∀ y ∈ Icc (0:ℝ) 1, ‖deriv V y‖ ≤ K*y)
    (hm : ∀ i, 0 ≤ m i) (ht : ∑ i, m i = M) (hM : M ≤ 1)
    {p : ι → ι → ℝ} (hp : ∀ i j, p i j ∈ Icc (0:ℝ) 1)
    (hs : ∀ i j, p i j = p j i) (hz : ∀ i, p i i = 1) :
    (∑ i, m i * ‖V (blendMass p m i) - V M‖) ≤
      2*K*M*(∑ i, ∑ j, if i < j then m i*m j*|p i j - 1| else 0) := by
  have h₀ : 0 ≤ M := (Finset.sum_nonneg fun i _ => hm i).trans_eq ht
  refine cut_sum hm hK h₀ (fun i j => p i j - 1)
    (fun i j => by rw [hs i j]) (fun i => by simp [hz]) _ ?_
  intro i
  have hi := blendMass_bounds hp hm i
  have h := (convex_Icc (0:ℝ) M).norm_image_sub_le_of_norm_deriv_le
    (fun y hy => hv y ⟨hy.1,hy.2.trans hM⟩)
    (fun y hy => (hV y ⟨hy.1,hy.2.trans hM⟩).trans (mul_le_mul_of_nonneg_left hy.2 hK))
    (right_mem_Icc.mpr h₀) (show blendMass p m i ∈ Icc 0 M from ⟨hi.1,hi.2.trans_eq ht⟩)
  simpa only [blendMass,sub_mul,one_mul,Finset.sum_sub_distrib,ht,Real.norm_eq_abs] using h

/-- Both estimates use the same constant for every finite ordered family. -/
theorem shock_cut {γ : ℝ} (hg : 1 < γ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type*} [Fintype ι] [LinearOrder ι]
      (m : ι → ℝ) (M : ℝ) (p : ℝ → ι → ι → ℝ) (t : ℝ),
      (∀ i, 0 ≤ m i) → ∑ i, m i = M → M ≤ 1 →
      (∀ i j, p t i j ∈ Icc (0:ℝ) 1) →
      (∀ s i j, p s i j = p s j i) → (∀ s i, p s i i = 1) →
      (∀ i j, DifferentiableAt ℝ (fun s => p s i j) t) →
      (∑ i, m i * ‖deriv (fun s => shockField γ (-1) (blendMass (p s) m i)) t‖) ≤
        2*K*M*(∑ i, ∑ j, if i < j then m i*m j*|deriv (fun s => p s i j) t| else 0) ∧
      (∑ i, m i * ‖shockField γ (-1) (blendMass (p t) m i) - shockField γ (-1) M‖) ≤
        2*K*M*(∑ i, ∑ j, if i < j then m i*m j*|p t i j - 1| else 0) := by
  obtain ⟨C,hC,hv,_⟩ := generator_bound hg
  have h := (shockField_smooth hg (-1)).differentiable (by simp)
  have h' (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) := (hv (-1) (Or.inl rfl) y hy).2
  refine ⟨C,hC,?_⟩
  intro ι _ _ m M p t hm ht hM hp hs hz hd
  exact ⟨cut_rate hC.le (fun y _ => h y) h' hm ht hM hp hs hz hd,
    cut_gap hC.le (fun y _ => h y) h' hm ht hM hp (hs t) (hz t)⟩

end Glass
