import Next.ActiveBudgets
import Next.SliceStates

open Finset Set
namespace Glass.MeetingOrder

/-- Feed the prefix bound, label survival and the actual ordered states
directly into the refined estimate. The two initial scales may vanish. -/
theorem tracked_slice {γ : ℝ} (hg : 1 < γ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {N : ℕ} {L R : ℕ → Finset ι}
    (H : MeetingOrder ι N L R) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {C V : ℝ}, 0 ≤ C → 8*C*H.stock w 0 ≤ 1 →
    (∀ k < N, (∑ i ∈ univ.filter (fun i => H.born i = k+1), w i) ≤
      C * (∑ i ∈ L k, w i) * (∑ j ∈ R k, w j)) →
    H.stock w 0 ≤ V → V ≤ 1 →
    ∀ {n m : ℕ}, n ≤ N → ∀ (x : Fin m → ℝ) (f : Fin m → SliceFront)
    (u : ℕ → ℝ × ℝ × ℝ), Monotone x →
    (∀ i, (f i).deltaState γ = u (i.val+1) - u i.val) → u m = u 0 →
    (∀ i, (f i).Small γ V) →
    (∀ j, |(f j).left| ≤ ∑ i ∈ H.activeAt n j.val 0, w i) →
    (∀ j, |(f j).right| ≤ ∑ i ∈ H.activeAt n j.val 2, w i) →
    (∀ j, (f j).extra ≤ ∑ i ∈ H.activeAt n j.val 3, w i) →
    (∀ i, H.family i = 3 → 0 < H.born i) →
    ∀ {a b : ℝ}, b-a ≤ 2 →
    (∀ (j : Fin m) i, i ∈ H.activeAt n j.val 0 → H.born i = 0 → DirectFlight a b (x j) false) →
    (∀ (j : Fin m) i, i ∈ H.activeAt n j.val 2 → H.born i = 0 → DirectFlight a b (x j) true) →
    let U := fun y => let j := (univ.filter fun i => x i ≤ y).card
                      acousticPair ((u j).1-(u 0).1,(u j).2.1-(u 0).2.1)
    (⨆ y ∈ Icc a b, ENNReal.ofReal ‖U y‖) + eVariationOn U (Icc a b) ≤
      ENNReal.ofReal (D*((4+8*C)*H.moving w 0)*V) := by
  obtain ⟨D,hD,hd⟩ := passive_slice hg
  refine ⟨D,hD,?_⟩
  intro ι _ _ N L R H w hw C V hc hs hcost hv hv' n m hn x f u hx hu htail
    hf hl hr he hz a b hab h₁ h₂ U
  obtain ⟨fresh,hp,hq,h₃,h₄⟩ := H.fresh_flight w hw hc hs hcost hn x f hl hr h₁ h₂
  obtain ⟨hm,ha⟩ := H.active_budgets w hw hc hs hcost hn f hl hr he hz
  obtain ⟨ht,hU⟩ := slice_states γ x f u hx hu htail
  have hA : 0 ≤ H.moving w 0 := sum_nonneg fun i _ => hw i
  have hv₀ := (hA.trans (H.moving_le w hw 0).1).trans hv
  have hm' : 4*H.moving w 0 ≤ (4+8*C)*H.moving w 0 :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hA
  have hb : 8*C*H.moving w 0*H.stock w 0 ≤ (4+8*C)*H.moving w 0*V :=
    (mul_le_mul_of_nonneg_left hv (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by norm_num)) hA) hv₀)
  rw [show U = acousticSlice γ x f from funext fun y => (hU y).1.symm]
  exact hd x f fresh hab (by positivity) hv₀ hv' hf ht (hm.trans hm') (ha.trans hb)
    hp (hq.trans hb) h₃ h₄

end Glass.MeetingOrder

