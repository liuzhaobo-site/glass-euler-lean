import PositiveTest12

/-! Approximation by smooth levels of height one. The error in
testing is independent of the supremum of the test function. -/
noncomputable section
open Set MeasureTheory
namespace Glass.EntropyLocal12

variable {L T : ℝ} {F : Test → ℝ} {μ : Measure Plane} {φ : Test}

theorem layer_estimate {x : ℝ} (hx : 0 ≤ x) (g : ℕ → ℝ)
    (hg : ∀ i, g i ∈ Icc (0:ℝ) 1) (h₀ : ∀ i : ℕ, x ≤ i → g i = 0)
    (h₁ : ∀ i, (↑(i+1 : ℕ) : ℝ) < x → g i = 1) (n : ℕ) (hn : x ≤ n) :
    |x - ∑ i ∈ Finset.range n, g i| ≤ 1 := by
  induction n with
  | zero =>
    have he : x = 0 := le_antisymm (by simpa using hn) hx
    simp [he]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases le_or_gt x (n:ℝ) with h|h
    · rw [h₀ n h,add_zero]
      exact ih h
    have he : (∑ i ∈ Finset.range n, g i) = n := by
      calc
        _ = ∑ _i ∈ Finset.range n, (1:ℝ) :=
          Finset.sum_congr rfl fun i hi => h₁ i
            (lt_of_le_of_lt (Nat.cast_le.mpr (Finset.mem_range.mp hi)) h)
        _ = _ := by simp
    rw [he,abs_le]
    rw [Nat.cast_succ] at hn
    constructor <;> linarith only [hn,h,(hg n).1,(hg n).2]

theorem PosTest.layer (h : PosTest L T F μ) (hp : IsTest L T φ) (i : ℕ) :
    ∃ g : Test, IsTest L T g ∧ (∀ z, g z ∈ Icc (0:ℝ) 1) ∧
      (∀ z, φ z ≤ i → g z = 0) ∧ (∀ z, (↑(i+1 : ℕ) : ℝ) < φ z → g z = 1) ∧
      |F g - ∫ z, g z ∂μ| ≤ (μ (level φ i)).toReal - (μ (level φ (i+1))).toReal := by
  have : IsFiniteMeasure μ := h.fin
  obtain ⟨g,hg,hg₀,hg₁,hlo,hhi⟩ := h.step hp i
  have hz (z) (h : z ∉ level φ i) : g z = 0 :=
    image_eq_zero_of_notMem_tsupport (mt (@hg.2.1 z) h)
  have hb (z) : g z ∈ Icc (0:ℝ) 1 := ⟨hg₀ z,(le_abs_self _).trans (hg.2.2 z)⟩
  refine ⟨g,hg.1,hb,fun z h => hz z (not_lt.mpr h),hg₁,?_⟩
  have hi := hg.1.1.continuous.integrable_of_hasCompactSupport (μ := μ) hg.1.2.1
  have ha : (μ (level φ (i+1))).toReal ≤ ∫ z, g z ∂μ := by
    have hm := (level_open hp (i+1)).measurableSet
    refine (integral_indicator_one (μ := μ) hm).symm.trans_le
      (integral_mono ((integrable_const _).indicator hm) hi ?_)
    intro z
    by_cases h : z ∈ level φ (i+1)
    · rw [indicator_of_mem h,hg₁ z h]
      exact le_rfl
    rw [indicator_of_notMem h]
    exact hg₀ z
  have ha' : (∫ z, g z ∂μ) ≤ (μ (level φ i)).toReal := by
    have hm := (level_open hp i).measurableSet
    refine (integral_mono hi ((integrable_const _).indicator hm) ?_).trans_eq
      (integral_indicator_one (μ := μ) hm)
    intro z
    by_cases h : z ∈ level φ i
    · rw [indicator_of_mem h]
      exact (hb z).2
    rw [indicator_of_notMem h,hz z h]
  rw [abs_le]
  constructor <;> linarith only [ha,ha',hlo,hhi]

theorem PosTest.bound (h : PosTest L T F μ) (hp : IsTest L T φ) (hn : ∀ z, 0 ≤ φ z) :
    |F φ - ∫ z, φ z ∂μ| ≤ 3*(μ univ).toReal := by
  have : IsFiniteMeasure μ := h.fin
  obtain ⟨θ,hθ,hθ₀,hθ₁⟩ := cutoff_test (show IsOpen (strip L T) from isOpen_Ioo.prod isOpen_Ioo)
    hp.2.1 hp.2.2 (Subset.refl _)
  have hF : F θ ≤ (μ univ).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _),h.eq _ isOpen_univ]
    exact mass_test _ ⟨hθ.1,subset_univ _,hθ.2.2⟩
  obtain ⟨M,hM⟩ := hp.2.1.exists_bound_of_continuous hp.1.continuous
  obtain ⟨n,hn'⟩ := exists_nat_gt M
  choose g hg hb h₀ h₁ hd using fun i => h.layer hp i
  let G := ∑ i ∈ Finset.range n, g i
  obtain ⟨hG,he⟩ := h.sum g hg (Finset.range n)
  have hb' (z) : |φ z - G z| ≤ θ z := by
    unfold G
    rw [Finset.sum_apply]
    by_cases hz : z ∈ tsupport φ
    · rw [hθ₁ z hz]
      exact layer_estimate (hn z) (fun i => g i z) (fun i => hb i z)
        (fun i => h₀ i z) (fun i => h₁ i z) n
        ((le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact (hM z).trans hn'.le))
    have hzero := image_eq_zero_of_notMem_tsupport hz
    have hzero' (i) : g i z = 0 := h₀ i z (hzero.trans_le (Nat.cast_nonneg i))
    simpa only [hzero,hzero',Finset.sum_const_zero,sub_zero,abs_zero] using hθ₀ z
  have hpos := h.mono hp (test_plus hG hθ.1) (fun z =>
    sub_le_iff_le_add'.mp (abs_le.mp (hb' z)).2)
  have hneg := h.mono hG (test_plus hp hθ.1) (fun z =>
    sub_le_iff_le_add'.mp (abs_le.mp ((abs_sub_comm _ _).trans_le (hb' z))).2)
  rw [h.add _ _ hG hθ.1] at hpos
  rw [h.add _ _ hp hθ.1] at hneg
  have hi := hp.1.continuous.integrable_of_hasCompactSupport (μ := μ) hp.2.1
  have hj := hG.1.continuous.integrable_of_hasCompactSupport (μ := μ) hG.2.1
  have hi' : |(∫ z, φ z ∂μ) - ∫ z, G z ∂μ| ≤ (μ univ).toReal := by
    rw [← integral_sub hi hj,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono (hi.sub hj).norm (integrable_const (1:ℝ)) ?_).trans_eq ?_)
    · intro z
      change ‖φ z - G z‖ ≤ 1
      rw [Real.norm_eq_abs]
      exact (hb' z).trans ((le_abs_self _).trans (hθ.2.2 z))
    · simp [measureReal_def]
  have hj' : |F G - ∫ z, G z ∂μ| ≤ (μ univ).toReal := by
    unfold G
    rw [he,show (fun z => (∑ i ∈ Finset.range n, g i) z) =
      (fun z => ∑ i ∈ Finset.range n, g i z) from funext fun z => Finset.sum_apply z _ _,
      integral_finsetSum _ (fun i _ => (hg i).1.continuous.integrable_of_hasCompactSupport
        (hg i).2.1),← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hd i)).trans ?_)
    rw [Finset.sum_range_sub' (fun i => (μ (level φ i)).toReal)]
    exact (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (subset_univ _)))
  rw [abs_le] at hi' hj' ⊢
  change F φ ≤ F G + F θ at hpos
  change F G ≤ F φ + F θ at hneg
  constructor <;> linarith only [hpos,hneg,hF,hi',hj']

end Glass.EntropyLocal12
