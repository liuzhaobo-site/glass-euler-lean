import MixedRate12

/-! Convert the right rate into local changes across the fronts of
the two rows. The tie convention uses speed first, then the second
row before the first for lines that coincide identically. -/
noncomputable section
open Set Real
namespace Glass.MixedGrid12
variable {n : ℕ} {a b : SlabData} {v : ℕ → ℕ → ℝ} {t r : ℝ}

theorem initial_sum (p : Fin n → Prop) [DecidablePred p]
    (h : ∀ i j, i ≤ j → p j → p i) (u : ℕ → ℝ) :
    (∑ i : Fin n, if p i then u (i.val+1) - u i.val else 0) =
      u (Finset.univ.filter p).card - u 0 := by
  let S := Finset.univ.filter p
  have hi : Function.Injective (Fin.val : Fin n → ℕ) := fun _ _ h => Fin.ext h
  have he : S.image Fin.val = Finset.range S.card := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro k hk
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr ((Fin.lt_card_filter_univ_iff_apply_of_imp (j := i)
        p (fun i j => h j i)).mpr (Finset.mem_filter.mp hi).2)
    · rw [Finset.card_range,Finset.card_image_of_injective S hi]
  rw [← Finset.sum_filter]
  change (∑ i ∈ S, (u (i.val+1) - u i.val)) = u S.card - u 0
  rw [← Finset.sum_image (f := fun k => u (k+1) - u k) hi.injOn,he,Finset.sum_range_sub]

def before (a b : SlabData) (t : ℝ) (i : Fin a.m) (j : Fin b.m) :=
  slabPos b t j < slabPos a t i ∨
    slabPos b t j = slabPos a t i ∧ b.s j ≤ a.s i

instance before_decidable (a b : SlabData) (t : ℝ) (i : Fin a.m) (j : Fin b.m) :
    Decidable (before a b t i j) := by unfold before; infer_instance

def seenX (a b : SlabData) (t : ℝ) (i : Fin a.m) :=
  (Finset.univ.filter fun j => before a b t i j).card

def seenY (a b : SlabData) (t : ℝ) (j : Fin b.m) :=
  (Finset.univ.filter fun i => ¬before a b t i j).card

theorem speed_mono (hr : t < r) (ha : Monotone (slabPos a r))
    {i j : Fin a.m} (hij : i ≤ j) (he : slabPos a t i = slabPos a t j) :
    a.s i ≤ a.s j := by
  have h := ha hij
  unfold slabPos at he h
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hr)
  linarith only [he,h]

theorem before_down (hr : t < r) (ht : Monotone (slabPos b t))
    (hb : Monotone (slabPos b r)) (i : Fin a.m) (j k : Fin b.m) (h : j ≤ k)
    (hp : before a b t i k) : before a b t i j := by
  rcases (ht h).eq_or_lt with he|hl
  · rcases hp with hl|⟨hk,hs⟩
    · exact Or.inl (he.trans_lt hl)
    exact Or.inr ⟨he.trans hk,(speed_mono hr hb h he).trans hs⟩
  rcases hp with hu|⟨hk,_⟩
  · exact Or.inl (hl.trans hu)
  exact Or.inl (hl.trans_eq hk)

theorem before_up (hr : t < r) (ht : Monotone (slabPos a t))
    (ha : Monotone (slabPos a r)) (j : Fin b.m) (i k : Fin a.m) (h : i ≤ k)
    (hp : ¬before a b t k j) : ¬before a b t i j := by
  intro h₁
  apply hp
  rcases h₁ with hl|⟨hi,hs⟩
  · exact Or.inl (hl.trans_le (ht h))
  rcases (ht h).eq_or_lt with he|hl
  · exact Or.inr ⟨hi.trans he,hs.trans (speed_mono hr ha h he)⟩
  exact Or.inl (hi.trans_lt hl)

theorem speed_split (a b : SlabData) (t : ℝ) (i : Fin a.m) (j : Fin b.m) (w : ℝ) :
    rightSpeed (slabPos a t i) (slabPos b t j) (a.s i) (b.s j) * w =
      a.s i * (if before a b t i j then w else 0) +
      b.s j * (if ¬before a b t i j then w else 0) := by
  rcases lt_trichotomy (slabPos a t i) (slabPos b t j) with h|h|h
  · simp [rightSpeed,before,h,h.ne',h.not_gt]
  · by_cases hs : b.s j ≤ a.s i
    · simp [rightSpeed,before,h,hs]
    simp [rightSpeed,before,h,hs,max_eq_right (le_of_not_ge hs)]
  simp [rightSpeed,before,h,h.not_gt]

def localRate (a b : SlabData) (v : ℕ → ℕ → ℝ) (t : ℝ) :=
  (∑ i : Fin a.m, a.s i * (v i.val (seenX a b t i)-v (i.val+1) (seenX a b t i))) +
  (∑ j : Fin b.m, b.s j * (v (seenY a b t j) j.val-v (seenY a b t j) (j.val+1)))

theorem rate_local (hr : t < r) (hat : Monotone (slabPos a t)) (har : Monotone (slabPos a r))
    (hbt : Monotone (slabPos b t)) (hbr : Monotone (slabPos b r)) :
    rate a b v t = localRate a b v t := by
  let P := fun (i : Fin a.m) (j : Fin b.m) => if before a b t i j then mixed v i.val j.val else 0
  let Q := fun (i : Fin a.m) (j : Fin b.m) => if ¬before a b t i j then mixed v i.val j.val else 0
  have hp (i : Fin a.m) : (∑ j, P i j) =
      dx v i.val (seenX a b t i) - dx v i.val 0 :=
    initial_sum (before a b t i) (before_down hr hbt hbr i) (dx v i.val)
  have hq (j : Fin b.m) : (∑ i, Q i j) =
      dy v (seenY a b t j) j.val - dy v 0 j.val := by
    refine Eq.trans ?_ (initial_sum (fun i => ¬before a b t i j)
      (before_up hr hat har j) (fun i => dy v i j.val))
    apply Finset.sum_congr rfl
    intro i _
    unfold Q
    split
    · unfold mixed dx dy; ring
    rfl
  have he :
      (∑ i, ∑ j, rightSpeed (slabPos a t i) (slabPos b t j) (a.s i) (b.s j) *
          mixed v i.val j.val) =
      (∑ i, a.s i * (dx v i.val (seenX a b t i) - dx v i.val 0)) +
      (∑ j, b.s j * (dy v (seenY a b t j) j.val - dy v 0 j.val)) := by
    simp only [speed_split,Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [← hp,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hq,Finset.mul_sum]
  unfold rate form localRate
  rw [he]
  simp only [mul_sub,Finset.sum_sub_distrib,dx,dy]
  ring

theorem local_growth {l T : ℝ} (hl : l ≤ r) (ha : ∀ t ∈ Icc l r, Monotone (slabPos a t))
    (hb : ∀ t ∈ Icc l r, Monotone (slabPos b t))
    (h : ∀ t ∈ Ico l r, localRate a b v t ≤ T) :
    cost a b v r ≤ cost a b v l + T*(r-l) := by
  apply cost_growth hl
  intro t ht
  have he := right_mem_Icc.mpr hl
  rw [rate_local ht.2 (ha t (Ico_subset_Icc_self ht)) (ha r he)
    (hb t (Ico_subset_Icc_self ht)) (hb r he)]
  exact h _ ht

end Glass.MixedGrid12
