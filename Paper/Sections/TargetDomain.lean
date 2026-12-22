import Paper.Sections.ScaleTarget

/-! §9.2. The product of target simplices and the simultaneous update of all generations. -/
noncomputable section
open Set
namespace Glass

def targetDomain (n : ℕ) (ι : Type) [Fintype ι] (c b : ℝ) : Set (Fin n → ι → ℝ) :=
  {m | ∀ j : Fin n, (∀ i, 0 ≤ m j i) ∧ (∑ i, m j i) ≤ generationMass c b j.val}

theorem targetDomain_spec (n : ℕ) (ι : Type) [Fintype ι] {c b : ℝ} (hb : 0 < b) :
    IsCompact (targetDomain n ι c b) ∧ Convex ℝ (targetDomain n ι c b) ∧
    (targetDomain n ι c b).Nonempty := by
  have hM (j : Fin n) : 0 ≤ generationMass c b j.val := by unfold generationMass; positivity
  have hc (j : Fin n) (i : ι) : Continuous (fun m : Fin n → ι → ℝ => m j i) :=
    (continuous_apply i).comp (continuous_apply j)
  have hclosed : IsClosed (targetDomain n ι c b) := by
    have eq : targetDomain n ι c b = ⋂ j : Fin n,
        ((⋂ i : ι, {m : Fin n → ι → ℝ | 0 ≤ m j i}) ∩
          {m | (∑ i, m j i) ≤ generationMass c b j.val}) := by
      ext m
      simp only [targetDomain, mem_ofPred_eq, mem_iInter, mem_inter_iff]
    rw [eq]
    exact isClosed_iInter fun j => (isClosed_iInter fun i =>
      isClosed_le continuous_const (hc j i)).inter
      (isClosed_le (continuous_finsetSum _ fun i _ => hc j i) continuous_const)
  refine ⟨?_,?_,0,fun j => ?_⟩
  · apply (isCompact_Icc (a := (0 : Fin n → ι → ℝ))
      (b := fun j _ => generationMass c b j.val)).of_isClosed_subset hclosed
    intro m hm
    exact ⟨fun j => (hm j).1, fun j i =>
      (Finset.single_le_sum (fun l _ => (hm j).1 l) (Finset.mem_univ i)).trans (hm j).2⟩
  · intro x hx y hy a d ha hd had j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨fun i => add_nonneg (mul_nonneg ha ((hx j).1 i)) (mul_nonneg hd ((hy j).1 i)), ?_⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hx j).2 ha)
      (mul_le_mul_of_nonneg_left (hy j).2 hd)).trans_eq (by rw [← add_mul, had, one_mul])
  · simp [hM j]

variable {n : ℕ} {ι : Type} [Fintype ι] {c b : ℝ}

def targetUpdate (W : Fin n → ι → ℝ) (c b : ℝ) (j : Fin n) :=
  scaledTarget (W j) (generationMass c b j.val)

theorem targetUpdate_mem (hc : 0 < c) (hb : 0 < b) {W : Fin n → ι → ℝ}
    (hw : ∀ j i, 0 ≤ W j i) : targetUpdate W c b ∈ targetDomain n ι c b := by
  intro j
  have hM : 0 < generationMass c b j.val := by unfold generationMass; positivity
  exact ⟨scaledTarget_nonneg hM (hw j), scaledTarget_sum hM (W j)⟩

theorem targetUpdate_continuous (hc : 0 < c) (hb : 0 < b) :
    Continuous (fun W : Fin n → ι → ℝ => targetUpdate W c b) := by
  apply continuous_pi
  intro j
  have hM : 0 < generationMass c b j.val := by unfold generationMass; positivity
  exact (scaledTarget_continuous (ι := ι) hM).comp (continuous_apply j)

end Glass
