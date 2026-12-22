import Paper.Sections.FrontIntegral

open Set MeasureTheory
namespace Glass

/-- The same bound applies to every straight segment, including those
which enter or leave the spatial observation window. -/
theorem front_test_bound {L T : ℝ} {φ : Test} (hφ : IsTest L T φ) (hp : ∀ z, 0 ≤ φ z) :
    ∃ B : ℝ, 0 < B ∧ ∀ (l r s a : ℝ), l ≤ r →
      (∫ t in Ioo l r, φ (t,a+s*t)) ∈ Icc 0 (B*(r-l)) := by
  obtain ⟨C,hC⟩ := hφ.2.1.exists_bound_of_continuous hφ.1.continuous
  let B := max C 1
  refine ⟨B,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro l r s a hl
  have hc : Continuous (fun t => φ (t,a+s*t)) :=
    hφ.1.continuous.comp (continuous_id.prodMk (continuous_const.add
      (continuous_const.mul continuous_id)))
  have hi : IntegrableOn (fun t => φ (t,a+s*t)) (Ioo l r) :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  refine ⟨integral_nonneg (fun _ => hp _), (integral_mono hi (integrable_const B)
    (fun t => (le_abs_self _).trans ((hC (t,a+s*t)).trans (le_max_left _ _)))).trans_eq ?_⟩
  rw [setIntegral_const, Real.volume_real_Ioo_of_le hl, smul_eq_mul, mul_comm]

/-- Time nodes may repeat. The endpoints discarded from each slab are
null, as seen by integrating first in space. -/
theorem slab_integral_sum {L T : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : IntegrableOn F (strip L T)) (N : ℕ) (t : ℕ → ℝ)
    (ht : MonotoneOn t (Iic N)) (h₀ : t 0 = 0) (hT : t N = T) :
    (∫ z in strip L T, F z) = ∑ k ∈ Finset.range N,
      ∫ z in Ioo (t k) (t (k+1)) ×ˢ Ioo (0:ℝ) L, F z := by
  have hpos : 0 ≤ T := by
    rw [← h₀, ← hT]
    exact ht (Nat.zero_le _) (Nat.le_refl N) (Nat.zero_le _)
  have hle (k) (hk : k < N) : t k ≤ t (k+1) :=
    ht hk.le (Nat.succ_le_of_lt hk) (Nat.le_succ k)
  have hsub (k) (hk : k < N) : Ioo (t k) (t (k+1)) ⊆ Ioo 0 T := by
    refine Ioo_subset_Ioo ?_ ?_
    · rw [← h₀]
      exact ht (Nat.zero_le _) hk.le (Nat.zero_le _)
    · rw [← hT]
      exact ht (Nat.succ_le_of_lt hk) (Nat.le_refl N) (Nat.succ_le_of_lt hk)
  rw [Measure.volume_eq_prod, strip] at hF ⊢
  let G := fun s => ∫ x in Ioo (0:ℝ) L, F (s,x)
  have hG : IntegrableOn G (Ioo 0 T) := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hF
    exact hF.integral_prod_left
  have hi (k) (hk : k < N) : IntervalIntegrable G volume (t k) (t (k+1)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (hle k hk)).mpr (hG.mono_set (hsub k hk))
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [h₀,hT,intervalIntegral.integral_of_le hpos,integral_Ioc_eq_integral_Ioo] at hsum
  rw [setIntegral_prod _ hF]
  refine hsum.symm.trans (Finset.sum_congr rfl fun k hk => ?_)
  have hn := Finset.mem_range.mp hk
  rw [intervalIntegral.integral_of_le (hle k hn), integral_Ioc_eq_integral_Ioo,
    setIntegral_prod F (hF.mono_set (Set.prod_mono (hsub k hn) (Subset.refl _)))]

end Glass
