import BehindBand12
open Finset
noncomputable section
namespace Glass.Walk12.Chain
open New12 Initial12 Interaction12 Evolution12

def index (b : SlabData) (t y : ℝ) := (univ.filter (fun j => slabPos b t j ≤ y)).card

theorem read_left {b : SlabData} {t y : ℝ} (hm : Monotone (slabPos b t))
    (l : Fin b.m) (hy : y < slabPos b t l) :
    ∃ i : Fin b.m, index b t y = i.val ∧ i ≤ l ∧ y < slabPos b t i := by
  let S := univ.filter (fun j => slabPos b t j ≤ y)
  have hl : S ⊆ Iio l := by
    intro j hj
    exact mem_Iio.mpr (lt_of_not_ge fun he => hy.not_ge ((hm he).trans (mem_filter.mp hj).2))
  have he : S.card ≤ l.val := (card_le_card hl).trans_eq (Fin.card_Iio l)
  let i : Fin b.m := ⟨S.card,he.trans_lt l.isLt⟩
  refine ⟨i,rfl,he,?_⟩
  by_contra! hn
  have hs : Iic i ⊆ S := fun j hj => mem_filter.mpr ⟨mem_univ _,(hm (mem_Iic.mp hj)).trans hn⟩
  have h := card_le_card hs
  rw [Fin.card_Iic] at h
  exact Nat.not_succ_le_self _ h

theorem read_right {b : SlabData} {t y : ℝ} (hm : Monotone (slabPos b t))
    (l : Fin b.m) (hy : slabPos b t l ≤ y) :
    l.val+1 ≤ index b t y ∧ index b t y ≤ b.m := by
  let S := univ.filter (fun j => slabPos b t j ≤ y)
  have ht : Iic l ⊆ S := fun j hj => mem_filter.mpr ⟨mem_univ _,(hm (mem_Iic.mp hj)).trans hy⟩
  exact ⟨(Fin.card_Iic l).symm.trans_le (card_le_card ht),
    (card_le_univ S).trans_eq (Fintype.card_fin _)⟩
end Glass.Walk12.Chain
