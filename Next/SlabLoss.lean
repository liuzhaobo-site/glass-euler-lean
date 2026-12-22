import Next.SlabTest
import Next.RowLoss

open Set MeasureTheory
namespace Glass

/-- On one time slab, the positive entropy defects control the tested
sum even when some of the individual signed losses are negative. -/
theorem slab_loss {γ L T : ℝ} (hg : 1 < γ) {E Q : State → ℝ} (h : EntropyPair γ E Q)
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) {S : ℝ} (hS : 0 ≤ S) {φ : Test}
    (hφ : IsTest L T φ) (hp : ∀ z, 0 ≤ φ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι] (p q : ι → ℝ × ℝ × ℝ)
      (f : ι → SliceFront) (s a : ι → ℝ) {δ A B l r : ℝ}, l ≤ r → 0 ≤ δ →
    (∀ i, (f i).OnRow γ δ S K (p i) (q i) (s i)) →
    (∑ i, (f i).physicalMass) ≤ A → (∑ i, (f i).extra) ≤ B →
    (∑ i, fluxLoss E Q (s i) (rowGas γ (p i)) (rowGas γ (q i)) *
      ∫ t in Ioo l r, φ (t,a i+s i*t)) ≤ C * (δ*A+B) * (r-l) := by
  obtain ⟨D,hD,H⟩ := row_loss hg h hK hS
  obtain ⟨M,hM,G⟩ := front_test_bound hφ hp
  refine ⟨D*M,mul_pos hD hM,?_⟩
  intro ι _ p q f s a δ A B l r hl hδ hf ha hb
  have hrow := H p q f s hδ hf ha hb
  have hsum := mul_le_mul_of_nonneg_right hrow (mul_nonneg hM.le (sub_nonneg.mpr hl))
  refine le_trans ?_ (hsum.trans_eq (by ring))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := G l r (s i) (a i) hl
  exact mul_le_mul (le_max_left _ _) hi.2 hi.1 (le_max_right _ _)

end Glass
