import Next.FreshFlight

open Finset
namespace Glass.MeetingOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} {L R : ℕ → Finset ι}

theorem active_mass (H : MeetingOrder ι N L R) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (n m : ℕ) (k : Fin 4) (hk : k ≠ 1) :
    (∑ j : Fin m, ∑ i ∈ H.activeAt n j.val k, w i) ≤ H.moving w n := by
  refine le_trans ?_ (H.location_mass w hw n m (univ.filter (fun i =>
    H.born i ≤ n ∧ H.family i ≠ 1)))
  refine sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hw i
  intro i hi
  obtain ⟨hp,hb,_,he⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hb,fun h => hk (he.symm.trans h)⟩,hp⟩

theorem active_budgets (H : MeetingOrder ι N L R) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {C : ℝ} (hc : 0 ≤ C) (hs : 8*C*H.stock w 0 ≤ 1)
    (hcost : ∀ k < N, (∑ i ∈ univ.filter (fun i => H.born i = k+1), w i) ≤
      C * (∑ i ∈ L k, w i) * (∑ j ∈ R k, w j))
    {n m : ℕ} (hn : n ≤ N) (f : Fin m → SliceFront)
    (hc₀ : ∀ j, |(f j).left| ≤ ∑ i ∈ H.activeAt n j.val 0, w i)
    (hc₂ : ∀ j, |(f j).right| ≤ ∑ i ∈ H.activeAt n j.val 2, w i)
    (hc₃ : ∀ j, (f j).extra ≤ ∑ i ∈ H.activeAt n j.val 3, w i)
    (hz : ∀ i, H.family i = 3 → 0 < H.born i) :
    (∑ j, (|(f j).left|+|(f j).right|)) ≤ 4*H.moving w 0 ∧
    (∑ j, (f j).extra) ≤ 8*C*H.moving w 0*H.stock w 0 := by
  have hp := H.prefix_mass w hw hc hs hcost n hn
  constructor
  · have h₁ := (sum_le_sum (fun j _ => hc₀ j)).trans (H.active_mass w hw n m 0 (by decide))
    have h₂ := (sum_le_sum (fun j _ => hc₂ j)).trans (H.active_mass w hw n m 2 (by decide))
    rw [sum_add_distrib]
    linarith only [h₁,h₂,(H.moving_le w hw n).2,hp.2.1]
  · refine le_trans ?_ ((H.fresh_mass w hw n m).trans hp.1)
    refine sum_le_sum fun j _ => (hc₃ j).trans ?_
    refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hw i
    intro i hi
    obtain ⟨hp',hb,_,he⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hz i he,hb⟩,hp'⟩

end Glass.MeetingOrder

