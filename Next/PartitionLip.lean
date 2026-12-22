import Paper.Sections.Compact

open MeasureTheory Set
namespace Glass

/-- A finite family of time slabs with a common Lipschitz constant.
The hypothesis compares actual slices at the endpoints, so no continuity
or extra cost at an interaction time is assumed. -/
theorem partition_lip {L T C : ℝ} {U : Path}
    (hi : ∀ t ∈ Icc 0 T, Integrable (U t) (dx L))
    (N : ℕ) (τ : ℕ → ℝ) (ht : MonotoneOn τ (Iic N)) (h₀ : τ 0 = 0) (hT : τ N = T)
    (hb : ∀ k < N, ∀ s ∈ Icc (τ k) (τ (k+1)), ∀ t ∈ Icc (τ k) (τ (k+1)),
      l1 L (U t) (U s) ≤ C * |t-s|) : LipBound L T C U := by
  have hmem (k : ℕ) (hk : k ≤ N) : τ k ∈ Icc 0 T :=
    ⟨h₀ ▸ ht (Nat.zero_le _) hk (Nat.zero_le _),
      hT ▸ ht hk (Nat.le_refl _) hk⟩
  have bound (k : ℕ) (hk : k ≤ N) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (htt : t ≤ τ k) :
      l1 L (U t) (U s) ≤ C * |t-s| := by
    induction k generalizing s t with
    | zero =>
      rw [h₀] at htt
      have he : s = t := le_antisymm hst (htt.trans hs)
      simp [he, l1]
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      by_cases hu : t ≤ τ k
      · exact ih hk' s t hs hst hu
      have ht' := le_of_not_ge hu
      rcases le_total (τ k) s with ha | ha
      · exact hb k hk s ⟨ha,hst.trans htt⟩ t ⟨ht',htt⟩
      have hk₁ := ht hk' hk (Nat.le_succ k)
      have hn := htt.trans (hmem _ hk).2
      refine (l1_tri (hi t ⟨hs.trans hst,hn⟩) (hi _ (hmem k hk')) (hi s ⟨hs,hst.trans hn⟩)).trans ?_
      refine (add_le_add (hb k hk _ ⟨le_rfl,hk₁⟩ t ⟨ht',htt⟩)
        (ih hk' s (τ k) hs ha le_rfl)).trans_eq ?_
      rw [abs_of_nonneg (sub_nonneg.mpr ht'),abs_of_nonneg (sub_nonneg.mpr ha),
        abs_of_nonneg (sub_nonneg.mpr hst)]
      ring
  intro s hs t ht'
  rcases le_total s t with h | h
  · exact bound N le_rfl s t hs.1 h (ht'.2.trans_eq hT.symm)
  rw [l1_swap, abs_sub_comm]
  exact bound N le_rfl t s ht'.1 h (hs.2.trans_eq hT.symm)

end Glass
