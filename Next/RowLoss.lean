import Next.AuxiliaryLoss
import Next.SliceFront

open Set
namespace Glass

namespace SliceFront

noncomputable def physicalMass : SliceFront → ℝ
  | wave _ _ σ => |σ|
  | auxiliary _ => 0

def OnRow (γ δ S : ℝ) (K : Set (ℝ × ℝ × ℝ)) (p q : ℝ × ℝ × ℝ) (s : ℝ) :
    SliceFront → Prop
  | wave a i σ => a = p ∧ q = spaceWave γ i σ p ∧ FrontAccuracy γ δ K p i σ s
  | auxiliary e => p ∈ K ∧ q ∈ K ∧ q-p = e ∧ |s| ≤ S

end SliceFront

theorem row_loss {γ : ℝ} (hg : 1 < γ) {E Q : State → ℝ} (h : EntropyPair γ E Q)
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) {S : ℝ} (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι] (p q : ι → ℝ × ℝ × ℝ)
      (f : ι → SliceFront) (s : ι → ℝ) {δ A B : ℝ}, 0 ≤ δ →
    (∀ i, (f i).OnRow γ δ S K (p i) (q i) (s i)) →
    (∑ i, (f i).physicalMass) ≤ A →
    (∑ i, (f i).extra) ≤ B →
    (∑ i, max (fluxLoss E Q (s i) (rowGas γ (p i)) (rowGas γ (q i))) 0) ≤
      C * (δ*A+B) := by
  obtain ⟨D,hD,H⟩ := physical_loss hg h hK
  obtain ⟨F,hF,G⟩ := auxiliary_loss hg h hK hS
  let C := max D F
  have hC : 0 < C := lt_max_of_lt_left hD
  refine ⟨C,hC,?_⟩
  intro ι _ p q f s δ A B hδ hf ha hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left ha hδ) hb) hC.le)
  rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh := hf i
  cases he : f i with
  | wave a j σ =>
    rw [he] at hh
    obtain ⟨_,hq,hj⟩ := hh
    rw [hq,SliceFront.physicalMass,SliceFront.extra,add_zero,← mul_assoc]
    exact max_le ((H _ _ _ _ _ hj).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ) (abs_nonneg _))) (by positivity)
  | auxiliary e =>
    rw [he] at hh
    obtain ⟨hp,hq,he',hs⟩ := hh
    rw [SliceFront.physicalMass,SliceFront.extra,mul_zero,zero_add,← he']
    exact max_le (((le_abs_self _).trans (G _ hp _ hq _ hs)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) (by positivity)

end Glass

