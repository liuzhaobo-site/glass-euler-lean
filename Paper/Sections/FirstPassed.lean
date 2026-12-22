import Paper.Sections.CellCost
import Paper.Sections.PaidCost

/-! §§9.1–9.2. The cost with index k defines W_{k+1}. The first search
starts at generation one, so generation zero is never asked to have
completed its meeting. Equalities at the threshold are admitted. -/
open Set Real
namespace Glass

variable {H y w t : ℝ} {n j : ℕ}

theorem mem_chargeTimes_iff {Y : ℝ → ℝ} :
    t ∈ chargeTimes j H y w Y ↔ t ∈ Icc 0 H ∧ (j = 0 ∨ y-w ≤ Y t) := by
  by_cases h : j = 0 <;> simp [chargeTimes,h]

/-- Positive cost indices 1,...,n, including the fallback at n.
Each preceding generation still permits sampling at this same time. -/
theorem first_passed (hn : 1 ≤ n) (Y : ℕ → ℝ → ℝ) (y w : ℝ) (ht : t ∈ Icc 0 H) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ (j = n ∨ Y j t < y-w) ∧
      t ∈ chargeTimes (j-1) H y w (Y (j-1)) ∧
      ∀ k < j, t ∈ chargeTimes k H y w (Y k) := by
  obtain ⟨j,hj,hu,hprev,hnext⟩ := first_unpaid hn (fun k => Y k t) y w
  have hp (k : ℕ) (hk : k < j) : t ∈ chargeTimes k H y w (Y k) := by
    apply mem_chargeTimes_iff.mpr
    exact ⟨ht,or_iff_not_imp_left.mpr fun h => hprev k (Nat.one_le_iff_ne_zero.mpr h) hk⟩
  exact ⟨j,hj,hu,hu.eq_or_lt.imp_right hnext,hp _ (by omega),hp⟩

/-- An alternative search including generation zero. In this version
j = 0 is allowed and j-1 truncates to zero. This is not needed for
the paper's positive-index W_j. -/
theorem first_passed_from_zero (n : ℕ) (Y : ℕ → ℝ → ℝ) (y w : ℝ) (ht : t ∈ Icc 0 H) :
    ∃ j ≤ n, (j = n ∨ Y j t < y-w) ∧ t ∈ chargeTimes j H y w (Y (j-1)) := by
  by_cases hz : n = 0 ∨ Y 0 t < y-w
  · exact ⟨0,Nat.zero_le n,hz.imp_left Eq.symm,mem_chargeTimes_iff.mpr ⟨ht,Or.inl rfl⟩⟩
  obtain ⟨hn,h₀⟩ := not_or.mp hz
  obtain ⟨j,hj,hu,hd,hs,_⟩ := first_passed (Nat.one_le_iff_ne_zero.mpr hn) Y y w ht
  refine ⟨j,hu,hd,mem_chargeTimes_iff.mpr ⟨ht,Or.inr ?_⟩⟩
  rcases (mem_chargeTimes_iff.mp hs).2 with he|he
  · rw [he]
    exact le_of_not_gt h₀
  exact he

variable {T : Type*}

/-- A pointwise estimate only needs continuity of the sampled function
on the closed time interval. The allowed set contains t itself. -/
theorem cellCost_dominates {Y F : T → ℝ → ℝ} {z : T} (hw : 0 < w)
    (hf : ContinuousOn (F z) (Icc 0 H)) (ht : t ∈ chargeTimes j H y w (Y z)) :
    w * F z t ≤ cellCost j H y w Y F z ∧ F z t ≤ cellCost j H y w Y F z / w := by
  have hsub : chargeTimes j H y w (Y z) ⊆ Icc 0 H :=
    fun _ hs => (mem_chargeTimes_iff.mp hs).1
  have hbd := (isCompact_Icc.bddAbove_image hf).mono (image_mono (f := F z) hsub)
  have he : w * F z t ≤ cellCost j H y w Y F z :=
    mul_le_mul_of_nonneg_left (le_csSup hbd (mem_image_of_mem (F z) ht)) hw.le
  exact ⟨he,(le_div_iff₀ hw).mpr ((mul_comm _ _).trans_le he)⟩

theorem first_passed_cost (hn : 1 ≤ n) (Y F : ℕ → T → ℝ → ℝ) (z : T)
    (y : ℝ) (hw : 0 < w) (ht : t ∈ Icc 0 H)
    (hf : ∀ k < n, ContinuousOn (F k z) (Icc 0 H)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ (j = n ∨ Y j z t < y-w) ∧
      t ∈ chargeTimes (j-1) H y w (Y (j-1) z) ∧
      w * F (j-1) z t ≤ cellCost (j-1) H y w (Y (j-1)) (F (j-1)) z ∧
      F (j-1) z t ≤ cellCost (j-1) H y w (Y (j-1)) (F (j-1)) z / w := by
  obtain ⟨j,hj,hu,hn',hs,_⟩ := first_passed hn (fun k => Y k z) y w ht
  exact ⟨j,hj,hu,hn',hs,cellCost_dominates hw (hf _ (by omega)) hs⟩

/-- The cost premise in paid_projection_point and paid_cost, with the
same sampled density in each generation as in (9.2). -/
theorem cellCost_paid_bound {Y : ℕ → T → ℝ → ℝ} {F : T → ℝ → ℝ} {z : T}
    (hw : 0 < w) (ht : t ∈ Icc 0 H) (hf : ContinuousOn (F z) (Icc 0 H))
    {W : ℕ → ℝ} (hW : ∀ k < n, W (k+1) = cellCost k H y w (Y k) F z) :
    ∀ k < n, (k = 0 ∨ y-w ≤ Y k z t) → w * F z t ≤ W (k+1) := by
  intro k hk hy
  rw [hW k hk]
  exact (cellCost_dominates (Y := Y k) (y := y) (j := k) hw hf
    (mem_chargeTimes_iff.mpr ⟨ht,hy⟩)).1

/-- The correction estimate with the maxima fixed by the actual cell
formula. The final weight is used even though it has no assigned wave. -/
theorem cellCost_paid_projection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : ℕ → T → ℝ → ℝ} {F : T → ℝ → ℝ} {z : T} {W : ℕ → ℝ}
    {a c c₀ C qₗ qᵣ : ℝ} {d bracket : E} (hn : 1 ≤ n)
    (hw : 0 < w) (ht : t ∈ Icc 0 H) (hf : ContinuousOn (F z) (Icc 0 H))
    (hW : ∀ k < n, W (k+1) = cellCost k H y w (Y k) F z)
    (ha : 0 < a) (hc : 0 < c) (hC : 0 < C) (h₀ : 0 < c₀)
    (hsmall : c₀ ≤ (a*c/(2*C))^2) (hpos : ∀ j, 1 ≤ j → j ≤ n → 0 ≤ W j)
    (hl : 0 ≤ qₗ) (hd : ‖d‖ ≤ C * F z t)
    (hr : ∀ j, 1 ≤ j → j < n → Y j z t < y-w → c*W j/(√c₀*w) ≤ qᵣ)
    (hb : a*qₗ*qᵣ ≤ ‖bracket‖) :
    projectionLoss (‖bracket‖/2) (qₗ • d) ≤ C*qₗ*W n/w ∧
      (‖qₗ • d‖ ≤ ‖bracket‖/2 ∨ ‖qₗ • d‖ ≤ C*qₗ*W n/w) :=
  paid_projection_point hn (fun j => Y j z t) W ha hc hC h₀ hsmall hw hpos hl
    (cellCost_paid_bound hw ht hf hW) hd hr hb

end Glass
