import RunCost12
/-! Relate the restricted horizontal metric to the whole-line metric.
The initial support follows from the label window, including empty
slots and fronts whose strength is zero. -/
noncomputable section
open Set MeasureTheory Filter Real
namespace Glass.Evolution12
open New12 Initial12 Run
variable {γ X L C H T δ B S : ℝ} {K : Set Point} {n m k : ℕ} {U W : Path}

private theorem tail_constant {a : SlabData} {t l r y : ℝ}
    (h : Monotone (slabPos a t)) (hl : slabState γ a 0 = reference γ)
    (hr : a.p a.m = a.p 0)
    (hJ : ∀ i : Fin a.m, slabPos a t i ∉ Icc l r →
      slabState γ a (i.val+1) = slabState γ a i.val)
    (hy : y < l ∨ r ≤ y) : slabProfile γ a t y = reference γ := by
  let v (j : ℕ) := ‖slabState γ a j-reference γ‖
  have h₀ : v 0 = 0 := by simp [v,hl]
  have hm : v a.m = 0 := by
    have h' : slabState γ a a.m = slabState γ a 0 := congrArg (rowGas γ) hr
    simp [v,h',hl]
  have hz (i : Fin a.m) (hi : slabPos a t i ∉ Icc l r) : v (i.val+1) - v i.val = 0 := by
    simp [v,hJ i hi]
  have he : leftTailSum (slabPos a t) (fun i => v (i.val+1) - v i.val) y = 0 := by
    unfold leftTailSum
    rcases hy with hyl|hyr
    · apply Finset.sum_eq_zero
      intro i _
      split
      · next hi => exact hz i (fun h' => hyl.not_ge (h'.1.trans hi))
      exact rfl
    refine (Finset.sum_congr rfl (g := fun i : Fin a.m => v (i.val+1)-v i.val) ?_).trans
      ((tail_total a.m v).trans (by rw [h₀,hm,sub_zero]))
    intro i _
    split
    · rfl
    next hi => exact (hz i (fun h' => hi (h'.2.trans hyr))).symm
  rw [tail_reconstruction _ _ h,h₀,sub_zero] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp he)

theorem Actual.initial_support (h : Actual γ X H δ B K U) (hg : 1 < γ)
    (hk : IsCompact K) {y : ℝ} (hy : y < 0 ∨ X ≤ y) : U 0 y = reference γ := by
  obtain ⟨G,ι,fi,de,C,M,m,r,_,_,he⟩ := h
  have ht : 0 ∈ Icc (G.t 0) (G.t (0+1)) := by
    rw [← r.start]
    exact ⟨le_rfl,r.time (Nat.zero_le _) (show 0+1 ≤ G.N+1 by omega) (Nat.zero_le _)⟩
  obtain ⟨h₀,_,_,_,hl,hr,_,_⟩ := he.2.2.2.2 0 (Nat.zero_le _)
  rw [(h₀ 0 ht).2]
  refine tail_constant (h₀ 0 ht).1 hl hr ?_ hy
  intro i hi
  have hzero : size ((G.b 0).f i) = 0 := by
    rw [r.exactSize 0 (Nat.zero_le _) i]
    apply Finset.sum_eq_zero
    intro j hj
    obtain ⟨hb,hd,hp⟩ := r.mem_occ.mp hj
    have hp' : r.tr.start j = i.val := hp
    have hw := r.window j (Nat.eq_zero_of_le_zero hb) hd
    rw [r.start,hp'] at hw
    exact (hi (by simpa [FrontHistory.position,i.isLt] using hw)).elim
  obtain ⟨D,_,bound⟩ := Swept.jump_bound hg hk
  have hj := bound i (r.accuracy 0 (Nat.zero_le _) i)
  rw [hzero,mul_zero] at hj
  exact sub_eq_zero.mp (norm_eq_zero.mp (hj.antisymm (norm_nonneg _)))

theorem Actual.integrable_shift (h : Actual γ X H δ B K U)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 8) :
    Integrable (fun y => U t y - reference γ) := by
  obtain ⟨G,ι,fi,de,C,M,m,r,_,_,he⟩ := h
  obtain ⟨k,hk,hk'⟩ := he.cover t ht
  obtain ⟨h₀,_,_,_,hl,hr,_,_⟩ := he.2.2.2.2 k hk
  obtain ⟨hs,hF⟩ := h₀ t hk'
  let a := G.b k
  let P := ∑ i, |slabPos a t i|
  let A := Ico (-P) P
  let j : ℝ → ℕ := fun x => (Finset.univ.filter fun i => slabPos a t i ≤ x).card
  let f := fun x => U t x - reference γ
  have hx (i : Fin a.m) : slabPos a t i ∈ Icc (-P) P :=
    abs_le.mp (Finset.single_le_sum (f := fun u => |slabPos a t u|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have eq : f = A.indicator f := by
    funext x
    by_cases ha : x ∈ A
    · exact (indicator_of_mem ha _).symm
    have hy : x < -P ∨ P ≤ x := by
      rw [show x ∈ A ↔ -P ≤ x ∧ x < P from Iff.rfl] at ha
      by_cases h' : -P ≤ x
      · exact Or.inr (le_of_not_gt fun e => ha ⟨h',e⟩)
      exact Or.inl (lt_of_not_ge h')
    rw [indicator_of_notMem ha]
    unfold f
    rw [hF,tail_constant hs hl hr (fun i hi => (hi (hx i)).elim) hy,sub_self]
  have hj : Monotone j := by
    intro y z hyz
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.trans hyz⟩
  have hf : Measurable f := by
    unfold f
    rw [hF]
    exact ((measurable_of_countable (slabState γ a)).comp hj.measurable).sub measurable_const
  let D := ∑ i ∈ Finset.range (a.m+1), ‖slabState γ a i-reference γ‖
  have hi : IntegrableOn f A := by
    refine IntegrableOn.of_bound (by simp [A,Real.volume_Ico]) hf.aestronglyMeasurable D ?_
    refine Eventually.of_forall fun x => ?_
    have hj' : j x ≤ a.m := by
      simpa [j] using Finset.card_le_card
        (Finset.filter_subset (fun i => slabPos a t i ≤ x) Finset.univ)
    unfold f
    rw [hF]
    exact Finset.single_le_sum (f := fun i => ‖slabState γ a i-reference γ‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj'))
  change Integrable f
  rw [eq]
  exact (integrable_indicator_iff measurableSet_Ico).mpr hi

def whole (f g : Profile) := ∫ x, ‖f x - g x‖

theorem Actual.window {δ' B' : ℝ} (h : Actual γ X H δ B K U)
    (h' : Actual γ X H δ' B' K W) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 8) (L : ℝ) :
    l1 L (U t) (W t) ≤ whole (U t) (W t) := by
  have hi := ((h.integrable_shift t ht).sub (h'.integrable_shift t ht)).norm
  simp only [Pi.sub_apply,sub_sub_sub_cancel_right] at hi
  exact setIntegral_le_integral hi (Eventually.of_forall fun x => norm_nonneg _)

theorem Actual.initial_whole {δ' B' : ℝ} (h : Actual γ X H δ B K U)
    (h' : Actual γ X H δ' B' K W) (hg : 1 < γ) (hk : IsCompact K)
    (hL : X ≤ L) : whole (U 0) (W 0) = l1 L (U 0) (W 0) := by
  unfold whole l1 dx
  rw [← integral_Ico_eq_integral_Ioo,← integral_indicator measurableSet_Ico]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ Ico (0:ℝ) L
  · rw [indicator_of_mem hx]
  have hh : x < 0 ∨ X ≤ x := by
    by_cases hx' : x < 0
    · exact Or.inl hx'
    exact Or.inr (hL.trans (le_of_not_gt fun e => hx ⟨le_of_not_gt hx',e⟩))
  rw [indicator_of_notMem hx]
  change ‖U 0 x - W 0 x‖ = 0
  rw [h.initial_support hg hk hh,h'.initial_support hg hk hh,
    sub_self,norm_zero]

def WholeComparison (γ X H : ℝ) (K : Set Point) (T : ℝ) :=
  ∀ {δ B δ' B' : ℝ} {U V : Path}, Actual γ X H δ B K U → Actual γ X H δ' B' K V →
    ∀ t ∈ Icc (0:ℝ) 8, whole (U t) (V t) ≤ T*(whole (U 0) (V 0) + (δ+B) + (δ'+B'))

theorem WholeComparison.comparison (h : WholeComparison γ X H K T)
    (hg : 1 < γ) (hk : IsCompact K) (hL : X ≤ L) : Comparison γ X L H K T := by
  intro δ B δ' B' U V hu hv t ht
  have hz := (hu.window hv t ht L).trans (h hu hv t ht)
  rw [hu.initial_whole hv hg hk hL] at hz
  exact hz

end Glass.Evolution12
