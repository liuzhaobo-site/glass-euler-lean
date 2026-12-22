import Next.AnchoredTrial
import Next.SlabShift
import Next.SlabMass
import Next.SlabNear
import Paper.Sections.ReverseLimit

open Set MeasureTheory Filter
namespace Glass

/-- Uniform estimates from the actual mass and speed budgets of a finite
front evolution. No time or space regularity is assumed of the path. -/
theorem anchored_estimates {γ : ℝ} {K : Set (ℝ × ℝ × ℝ)} (hg : 1 < γ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L T δ A B H S : ℝ} {p : State} {U : Path},
      0 < T → 0 ≤ S → A+B ≤ H → AnchoredTrial γ L T δ A B S K p U →
      Budget L T p (2*(C*H)) U ∧ LipBound L T (C*H*S) U := by
  obtain ⟨C,hC,hjump⟩ := slab_mass hg hK
  refine ⟨C,hC,?_⟩
  rintro L T δ A B H S p U hT hS hH ⟨_,N,t,ht,h₀,hN,hb⟩
  have hn : 0 < N := Nat.pos_of_ne_zero (by
    rintro rfl
    exact hT.ne (h₀.symm.trans hN))
  have hu (u : ℝ) (h : u ∈ Icc 0 T) : Near L p (2*(C*H)) (U u) := by
    obtain ⟨k,hk,he⟩ := partition_cover t hn (show u ∈ Icc (t 0) (t N) by rwa [h₀,hN])
    obtain ⟨b,hm,hf,ha,hd,hp,_⟩ := hb k hk
    have hj := (hjump b hf ha hd).trans (mul_le_mul_of_nonneg_left hH hC.le)
    have hf' := slab_near (γ := γ) (L := L) (hm u he).1
    rw [hp] at hf'
    have hv := near_slice_eq hf' (EventuallyEq.symm (hm u he).2)
    exact ⟨hv.1,hv.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hj (by norm_num)))⟩
  have hi := fun u h => (hu u h).1
  suffices hl : LipBound L T (C*H*S) U from ⟨⟨lip_continuous hi hl,hu⟩,hl⟩
  apply partition_lip hi N t ht h₀ hN
  intro k hk l hl r hr
  obtain ⟨b,hm,hf,ha,hd,_,hs⟩ := hb k hk
  have hj := (hjump b hf ha hd).trans (mul_le_mul_of_nonneg_left hH hC.le)
  obtain ⟨hl',el⟩ := hm l hl
  obtain ⟨hr',er⟩ := hm r hr
  rw [l1_of_eq er el]
  refine (slab_shift hl' hr' (slab_near hl').1 (slab_near hr').1).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hj hS) (abs_nonneg (r-l)))
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hs i) (norm_nonneg _)) (abs_nonneg _)

end Glass
