import Next.SlabWeak
import Next.PartitionLip

open Set MeasureTheory
namespace Glass

/-- The constant left tail is in the whole-line representation, and need
not be attained inside the observation window after fronts have moved. -/
def AnchoredTrial (γ L T δ A B S : ℝ) (K : Set (ℝ × ℝ × ℝ)) (p : State) (U : Path) : Prop :=
  0 ≤ δ ∧ ∃ (N : ℕ) (t : ℕ → ℝ), MonotoneOn t (Iic N) ∧ t 0 = 0 ∧ t N = T ∧
    ∀ k < N, ∃ b : SlabData, SlabMatch γ L (t k) (t (k+1)) U b ∧
      (∀ i : Fin b.m, (b.f i).OnRow γ δ S K (b.p i.val) (b.p (i.val+1)) (b.s i)) ∧
      (∑ i, (b.f i).physicalMass) ≤ A ∧ (∑ i, (b.f i).extra) ≤ B ∧
      slabState γ b 0 = p ∧ ∀ i, |b.s i| ≤ S

theorem anchored_trial {γ L T δ A B S : ℝ} {K : Set (ℝ × ℝ × ℝ)} {p : State} {U : Path}
    (h : AnchoredTrial γ L T δ A B S K p U) : SlabTrial γ L T δ A B S K U := by
  obtain ⟨hd,N,t,ht,h₀,hT,hb⟩ := h
  refine ⟨hd,N,t,ht,h₀,hT,?_⟩
  intro k hk
  obtain ⟨b,hm,hf,ha,he,_⟩ := hb k hk
  exact ⟨b,hm,hf,ha,he⟩

theorem trial_congr {γ L T δ A B S : ℝ} {K : Set (ℝ × ℝ × ℝ)} {U W : Path}
    (h : SlabTrial γ L T δ A B S K U) (he : ∀ t ∈ Icc 0 T, SliceEq L (W t) (U t)) :
    SlabTrial γ L T δ A B S K W := by
  obtain ⟨hd,N,t,ht,h₀,hT,hb⟩ := h
  refine ⟨hd,N,t,ht,h₀,hT,?_⟩
  intro k hk
  obtain ⟨b,hm,hf⟩ := hb k hk
  refine ⟨b,?_,hf⟩
  intro u hu
  have hr : Icc (t k) (t (k+1)) ⊆ Icc (0:ℝ) T := by
    rw [← h₀, ← hT]
    exact Icc_subset_Icc (ht (Nat.zero_le _) hk.le (Nat.zero_le _))
      (ht hk (Nat.le_refl _) hk)
  exact ⟨(hm _ hu).1, Filter.EventuallyEq.trans (he _ (hr hu)) (hm _ hu).2⟩

theorem partition_cover {N : ℕ} (t : ℕ → ℝ) (hN : 0 < N) {u : ℝ}
    (hu : u ∈ Icc (t 0) (t N)) : ∃ k < N, u ∈ Icc (t k) (t (k+1)) := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases le_or_gt (t k) u with h | h
    · exact ⟨k,Nat.lt_succ_self _,h,hu.2⟩
    have hp : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact h.not_ge hu.1)
    obtain ⟨i,hi,h'⟩ := ih hp ⟨hu.1,h.le⟩
    exact ⟨i,Nat.lt_succ_of_lt hi,h'⟩

end Glass
