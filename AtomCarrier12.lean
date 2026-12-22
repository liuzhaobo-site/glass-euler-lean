import JumpSign12
import Paper.Sections.TestSlice
import Mathlib.Analysis.Normed.Group.Tannery

/-! Convert the test identity into a Borel support statement.
No preselected measurable enumeration of the discontinuities is needed. -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal
namespace Glass.JumpSign12
variable {L T : ℝ} {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] {M : ℝ → ℝ → ℝ}

structure AtomicTests (L T : ℝ) (μ : Measure (ℝ × ℝ)) (M : ℝ → ℝ → ℝ) : Prop where
  sign : ∀ᵐ t ∂dx T, ∀ x, 0 ≤ M t x
  sums : ∀ ψ, IsTest L T ψ → ∀ᵐ t ∂dx T, Summable (fun x => ψ (t,x) * M t x)
  tests : ∀ ψ, IsTest L T ψ →
    Integrable (fun t => ∑' x, ψ (t,x) * M t x) (dx T) ∧
    (∫ z, ψ z ∂μ) = ∫ t, ∑' x, ψ (t,x) * M t x ∂dx T

theorem AtomicTests.compact (u : AtomicTests L T μ M)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hs : K ⊆ strip L T)
    (hz : ∀ᵐ t ∂dx T, ∀ x : ℝ, (t,x) ∈ K → M t x = 0) : μ K = 0 := by
  obtain ⟨V, ho, hKV, hc⟩ := normal_exists_closure_subset hK.isClosed (isOpen_Ioo.prod isOpen_Ioo) hs
  obtain ⟨g, hd, hr, hsup, he⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) ho hK.isClosed hKV
  have hg (x : ℝ × ℝ) : g x ∈ Icc (0 : ℝ) 1 := hr (mem_range_self x)
  let G := fun (n : ℕ) (z : ℝ × ℝ) => g z ^ (n+1)
  have ht (n : ℕ) : IsTest L T (G n) := by
    have hs' : tsupport (G n) ⊆ strip L T := by
      rw [tsupport,show support (G n) = _ from support_pow g (Nat.succ_ne_zero n),hsup]
      exact hc
    exact ⟨hd.pow _,(isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (isClosed_tsupport _) (hs'.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)),hs'⟩
  let A := fun n (t : ℝ) x => G n (t,x) * M t x
  let F := fun n t => ∑' x, A n t x
  have hi (n) : Integrable (F n) (dx T) := (u.tests _ (ht n)).1
  have hbound (t) (hn : ∀ x, 0 ≤ M t x) (n x) : ‖A n t x‖ ≤ A 0 t x := by
    dsimp only [A,G]
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hg _).1 _) (hn x))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (hg _).1 (hg _).2 (by omega)) (hn x)
  have hlim : Tendsto (fun n => ∫ t, F n t ∂dx T) atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂dx T)) := by
    refine tendsto_integral_of_dominated_convergence (F 0) (fun n => (hi n).aestronglyMeasurable)
      (hi 0) ?_ ?_
    · intro n
      filter_upwards [u.sign,u.sums _ (ht 0),u.sums _ (ht n)] with t hn h₀ h₁
      exact (norm_tsum_le_tsum_norm h₁.norm).trans (h₁.norm.tsum_le_tsum (hbound t hn n) h₀)
    filter_upwards [u.sign,u.sums _ (ht 0),hz] with t hn hsum hz
    have h (x : ℝ) : Tendsto (fun n => A n t x) atTop (𝓝 0) := by
      by_cases hx : (t,x) ∈ K
      · simp [A,hz x hx]
      have hl : g (t,x) < 1 := (hg _).2.lt_of_ne (mt (he _).mpr hx)
      have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (hg _).1 hl).comp (tendsto_add_atTop_nat 1)
      simpa only [A,G,Function.comp_apply,zero_mul] using hp.mul_const (M t x)
    have hm := tendsto_tsum_of_dominated_convergence (f:=fun n => A n t)
      (g:=fun _ => (0:ℝ)) hsum h (Eventually.of_forall (hbound t hn))
    simpa only [tsum_zero] using hm
  rw [integral_zero] at hlim
  have hz' : μ.real K ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun n => ?_)
    change μ.real K ≤ ∫ t, ∑' x, G n (t,x) * M t x ∂dx T
    rw [← (u.tests _ (ht n)).2]
    have hint : Integrable (G n) μ :=
      (ht n).1.continuous.integrable_of_hasCompactSupport (ht n).2.1
    refine le_trans ?_ (setIntegral_le_integral (s:=K) hint
      (Eventually.of_forall fun z => pow_nonneg (hg z).1 (n+1)))
    rw [setIntegral_congr_fun hK.measurableSet (g:=fun _ => (1:ℝ)) (by
      intro z hz'
      simp only [G,(he z).mp hz',one_pow]),setIntegral_const,smul_eq_mul,mul_one]
  exact (measureReal_eq_zero_iff (measure_ne_top μ K)).mp
    (le_antisymm hz' measureReal_nonneg)

theorem AtomicTests.null (u : AtomicTests L T μ M)
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (hs : A ⊆ strip L T)
    (hz : ∀ᵐ t ∂dx T, ∀ x : ℝ, (t,x) ∈ A → M t x = 0) : μ A = 0 := by
  by_contra h
  obtain ⟨K,hKA,hK,hpos⟩ := hA.exists_lt_isCompact (pos_of_ne_zero h)
  exact hpos.ne' (u.compact hK (hKA.trans hs) (hz.mono fun _ ht x hx => ht x (hKA hx)))

end Glass.JumpSign12
