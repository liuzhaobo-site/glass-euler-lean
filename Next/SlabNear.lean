import Next.SlabProfile
import Paper.Sections.SliceLimit

open Set
namespace Glass

/-- The counting index of the profile is nondecreasing in space, even
when several fronts coincide. Sorting identifies the actual order of
the states, but the norm estimate only uses this counting property. -/
theorem slab_near {γ L t : ℝ} {b : SlabData} (_hm : Monotone (slabPos b t)) :
    Near L (slabState γ b 0)
      (2 * ∑ i : Fin b.m, ‖slabState γ b (i.val+1) - slabState γ b i.val‖)
      (slabProfile γ b t) := by
  let u := slabState γ b
  let M := ∑ i : Fin b.m, ‖u (i.val+1) - u i.val‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hvar : eVariationOn u (Iic b.m) = ENNReal.ofReal M := by
    have h := eVariationOn.image_range_of_monotone u (monotone_id : Monotone (id : ℕ → ℕ)) b.m
    rw [Set.image_id] at h
    simp only [id_eq] at h
    unfold M
    rw [h,Fin.sum_univ_eq_sum_range (fun i => ‖u (i+1)-u i‖),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    exact Finset.sum_congr rfl fun i _ => by rw [edist_comm,edist_dist,dist_eq_norm]
  let j := fun y : ℝ => (Finset.univ.filter fun i => slabPos b t i ≤ y).card
  have hj : Monotone j := by
    intro y z hyz
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.trans hyz⟩
  have hb (y : ℝ) : j y ∈ Iic b.m := by
    unfold j
    simpa only [mem_Iic,Finset.card_univ,Fintype.card_fin] using
      Finset.card_le_card (Finset.filter_subset (fun i => slabPos b t i ≤ y) Finset.univ)
  refine near_limit (a := M) ⟨hM,by change M ≤ 2*M; linarith only [hM]⟩ ?_ ?_
  · intro y
    have h := (eVariationOn.edist_le u (hb y) (mem_Iic.mpr (Nat.zero_le b.m))).trans_eq hvar
    rw [edist_dist,dist_eq_norm] at h
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp h
  change eVariationOn (u ∘ j) (Ioo 0 L) ≤ ENNReal.ofReal (2*M-M)
  rw [show 2*M-M = M by ring,← hvar]
  exact eVariationOn.comp_le_of_monotoneOn u j (hj.monotoneOn _) (fun y _ => hb y)

end Glass
