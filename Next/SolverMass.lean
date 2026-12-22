import Next.EventSolver
import Next.SmallCost

open Finset Set
namespace Glass

theorem solver_mass {γ : ℝ} {K : Set (ℝ × ℝ × ℝ)} (hg : 1 < γ) (hK : IsCompact K) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∃ solve : (ℝ × ℝ × ℝ) → WaveEvent → WaveEvent.Result,
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} {L R : ℕ → Finset ι}
      (H : MeetingOrder ι N L R) (w : ι → ℝ) (p : ℕ → ℝ × ℝ × ℝ) (b : ℕ → WaveEvent),
    (∀ i, 0 ≤ w i) → H.stock w 0 ≤ ε →
    (∀ k < N, p k ∈ K ∧ (L k).Nonempty ∧ (R k).Nonempty ∧
      (b k).leftSize ≤ ∑ i ∈ L k, w i ∧ (b k).rightSize ≤ ∑ i ∈ R k, w i ∧
      (∑ i ∈ Finset.univ.filter (fun i => H.born i = k+1), w i) ≤
        WaveEvent.charge (solve (p k) (b k)) (b k)) →
    (∀ k < N, WaveEvent.Solves γ C (p k) (b k) (solve (p k) (b k))) ∧
    ∀ n ≤ N, H.stock w n - H.stock w 0 ≤ 8*C*H.moving w 0*H.stock w 0 ∧
      H.stock w n - H.stock w 0 ≤ H.moving w 0 ∧
      (∑ k ∈ Finset.range n, (∑ i ∈ L k, w i) * (∑ j ∈ R k, w j)) ≤
        8*H.moving w 0*H.stock w 0 := by
  obtain ⟨r,C,hr,hC,solve,Hs⟩ := WaveEvent.exists_solver hg hK
  refine ⟨min (r/2) (1/(8*C)),C,by positivity,hC,solve,?_⟩
  intro ι _ _ N L R H w p b hw he h
  obtain ⟨hr',hc⟩ := le_min_iff.mp he
  have hc' : 8*C*H.stock w 0 ≤ 1 := (le_div_iff₀' (by positivity : 0 < 8*C)).mp hc
  have ok (k : ℕ) (hk : k < N) (ht : H.stock w k ≤ 2*H.stock w 0) :
      WaveEvent.Solves γ C (p k) (b k) (solve (p k) (b k)) := by
    obtain ⟨hp,⟨l,hl⟩,⟨m,hm⟩,hL,hR,_⟩ := h k hk
    have hb : H.stock w k ≤ r := by linarith only [ht,hr']
    apply Hs _ hp
    · refine hL.trans (le_trans ?_ hb)
      unfold MeetingOrder.stock
      exact sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_filter.mpr ⟨mem_univ _,(H.incoming k hk i hi m hm).1⟩)
        (fun i _ _ => hw i)
    · refine hR.trans (le_trans ?_ hb)
      unfold MeetingOrder.stock
      exact sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_filter.mpr ⟨mem_univ _,(H.incoming k hk l hl i hi).2.2.1⟩)
        (fun i _ _ => hw i)
  have cost : ∀ k < N, (∑ i ∈ Finset.univ.filter (fun i => H.born i = k+1), w i) ≤
        C * (∑ i ∈ L k, w i) * (∑ j ∈ R k, w j) := by
    apply H.small_cost w hw hC.le hc'
    intro k hk ht
    obtain ⟨_,_,_,hl,hr,hb⟩ := h k hk
    have hs := (ok k hk ht).2.2.2
    exact hb.trans (hs.trans (mul_le_mul (mul_le_mul_of_nonneg_left hl hC.le) hr
      (b k).sizes.2 (mul_nonneg hC.le ((b k).sizes.1.trans hl))))
  have hbound := H.prefix_mass w hw hC.le hc' cost
  refine ⟨?_,hbound⟩
  intro k hk
  apply ok k hk
  linarith only [(hbound k hk.le).2.1,(H.moving_le w hw 0).1]

end Glass

