import Submission12

open Glass Glass.Submission12 Set
noncomputable section
namespace Recheck21

-- Current Theorem 1.2, lines 104–112. Create a higher-entropy target
-- within the actual scale selected by the theorem, then choose δ.
theorem prescribed {γ L : ℝ} (hg : 1 < γ) (hL : 0 < L) {p : State} (hp : Physical γ p) :
    ∃ q : State, Physical γ q ∧ entropy γ p < entropy γ q ∧
    ∃ ρ δ a A : ℝ, 0 < ρ ∧ 0 < δ ∧ 0 < a ∧ 0 < A ∧
      ComparableMin (FixedTimes γ L p ρ δ q) a A (L*(1+(entropy γ q-entropy γ p)/ρ^3)) := by
  obtain ⟨c,r,C,a,A,hc,hr,hC,ha,hA,H⟩ :=
    theorem_2_2 γ hg {p} isCompact_singleton (singleton_subset_iff.mpr hp)
  let t := c*r
  have ht : 0 < t := mul_pos hc hr
  let q := triple (p 0) (p 1) (p 2+t)
  have hq : pressure γ p < pressure γ q := by
    change (γ-1)/p 0*(p 2-p 1^2/2) < (γ-1)/p 0*(p 2+t-p 1^2/2)
    exact mul_lt_mul_of_pos_left (by linarith) (div_pos (sub_pos.mpr hg) hp.1)
  have hd : entropy γ p < entropy γ q := by
    have hv := Real.rpow_pos_of_pos hp.1 γ
    exact Real.log_lt_log (mul_pos hp.2 hv) (mul_lt_mul_of_pos_right hq hv)
  have hnorm : ‖q-p‖ = t := by
    apply (sq_eq_sq₀ (norm_nonneg _) ht.le).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (p 0-p 0)^2+(p 1-p 1)^2+(p 2+t-p 2)^2=t^2
    ring
  let δ := min t ((entropy γ q-entropy γ p)/C)
  have hδ : 0 < δ := lt_min ht (div_pos (sub_pos.mpr hd) hC)
  have phys : Physical γ q := ⟨hp.1,hp.2.trans hq⟩
  exact ⟨q,phys,hd,r,δ,a,A,hr,hδ,ha,hA,
    (H p (mem_singleton p) L r δ hL hr le_rfl hδ (min_le_left _ _)).2.1 q phys
      hnorm.le ((le_div_iff₀' hC).mp (min_le_right _ _))⟩

-- A velocity perturbation compensating kinetic energy preserves S.
theorem neutral {γ L : ℝ} (hg : 1 < γ) (hL : 0 < L) {p : State} (hp : Physical γ p) :
    ∃ q : State, Physical γ q ∧ p ≠ q ∧ entropy γ q = entropy γ p ∧
    ∃ ρ a A : ℝ, 0 < ρ ∧ 0 < a ∧ 0 < A ∧ ComparableMin (PairTimes γ L p ρ p q) a A L := by
  obtain ⟨c,r,C,a,A,hc,hr,_,ha,hA,H⟩ :=
    theorem_2_2 γ hg {p} isCompact_singleton (singleton_subset_iff.mpr hp)
  let t := min 1 (c*r/(2+|p 1|))
  have ht : 0 < t := by unfold t; positivity
  have hsmall : (2+|p 1|)*t ≤ c*r := (le_div_iff₀' (by positivity : 0 < 2+|p 1|)).mp
    (min_le_right _ _)
  have ht' : t ≤ 1 := min_le_left _ _
  let q := triple (p 0) (p 1+t) (p 2+t*(p 1+t/2))
  have eq : pressure γ q = pressure γ p := by
    change (γ-1)/p 0*(p 2+t*(p 1+t/2)-(p 1+t)^2/2) = (γ-1)/p 0*(p 2-p 1^2/2)
    ring
  have hq : Physical γ q := ⟨hp.1,eq.symm ▸ hp.2⟩
  have he : entropy γ q = entropy γ p := by
    change Real.log (pressure γ q*(p 0)^γ) = Real.log (pressure γ p*(p 0)^γ)
    rw [eq]
  have hn : p ≠ q := by
    intro e
    have h : p 1 = p 1+t := congrArg (fun u : State => u 1) e
    linarith
  have hd : ‖q-p‖ ≤ c*r := by
    have hb : |p 1+t/2| ≤ |p 1|+1 := (abs_add_le _ _).trans
      (add_le_add le_rfl (by rw [abs_of_pos (by positivity : 0 < t/2)]; linarith))
    refine le_trans ?_ hsmall
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ (2+|p 1|)*t)).mp
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    change (p 0-p 0)^2+(p 1+t-p 1)^2+(p 2+t*(p 1+t/2)-p 2)^2 ≤ _
    have hsq : (p 1+t/2)^2 ≤ (|p 1|+1)^2 := by
      rw [← sq_abs (p 1+t/2)]
      gcongr
    linarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg t),
      mul_nonneg (abs_nonneg (p 1)) (sq_nonneg t),sq_nonneg t]
  have h := (H p (mem_singleton p) L r (c*r) hL hr le_rfl (by positivity) le_rfl).2.2.1
    p q hp hq hn (by simpa using (mul_pos hc hr).le) hd
  exact ⟨q,hq,hn,he,r,a,A,hr,ha,hA,by simpa [he] using h.2 (by rw [he]; simp)⟩
end Recheck21
