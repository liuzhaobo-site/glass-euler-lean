import EntropyRep12

/-! A signed additive distribution controlled by a finite positive measure on
unit tests has the sharp integral bound on each nonnegative test. -/
noncomputable section
open Set MeasureTheory
namespace Glass.EntropyLocal12
variable {L T : ℝ} {F : Test → ℝ} {μ : Measure Plane} {φ : Test}

structure SignedBound (L T : ℝ) (F : Test → ℝ) (μ : Measure Plane) : Prop where
  add : TestAdd L T F
  fin : IsFiniteMeasure μ
  bound : ∀ {s : Set Plane} {ψ : Test}, IsOpen s → UnitTest L T s ψ →
    |F ψ| ≤ (μ s).toReal

theorem SignedBound.sum {ι : Type} (h : SignedBound L T F μ) (u : ι → Test)
    (hu : ∀ i, IsTest L T (u i)) (s : Finset ι) :
    IsTest L T (∑ i ∈ s, u i) ∧ F (∑ i ∈ s, u i) = ∑ i ∈ s, F (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    have ht := (unit_zero L T univ).1
    have ht' := h.add _ _ ht ht
    rw [zero_add] at ht'
    exact ⟨ht,by linarith⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,h.add _ _ (hu i) ih.1,ih.2]
    exact ⟨test_plus (hu i) ih.1,rfl⟩

theorem SignedBound.scale (h : SignedBound L T F μ) (hp : IsTest L T φ) (n : ℕ) :
    IsTest L T (fun x => (n : ℝ)*φ x) ∧ F (fun x => (n:ℝ)*φ x) = (n:ℝ)*F φ := by
  have he : (∑ _i ∈ Finset.range n, φ) = (fun x => (n:ℝ)*φ x) := by
    ext x
    rw [Finset.sum_apply]
    simp
  have hd := h.sum (fun _ : ℕ => φ) (fun _ => hp) (Finset.range n)
  rw [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hd
  exact hd

theorem SignedBound.layer (h : SignedBound L T F μ) (hp : IsTest L T φ) (i : ℕ) :
    ∃ g : Test, IsTest L T g ∧ (∀ z, g z ∈ Icc (0:ℝ) 1) ∧
      (∀ z, φ z ≤ i → g z = 0) ∧ (∀ z, (↑(i+1 : ℕ) : ℝ) < φ z → g z = 1) ∧
      |F g| - (∫ z, g z ∂μ) ≤ (μ (level φ i)).toReal - (μ (level φ (i+1))).toReal := by
  have : IsFiniteMeasure μ := h.fin
  let K := {z | (↑(i+1 : ℕ) : ℝ) ≤ φ z}
  have hk : K ⊆ level φ i := fun z hz =>
    lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self i) (show _ ≤ φ z from hz)
  have hK : IsCompact K := hp.2.1.of_isClosed_subset
    (isClosed_le continuous_const hp.1.continuous) (hk.trans (level_sub _))
  obtain ⟨g,hg,hg₀,hg₁⟩ := cutoff_test (level_open hp i) hK hk ((level_sub _).trans hp.2.2)
  have h₁ (z) (hz : z ∈ level φ (i+1)) : g z = 1 := hg₁ z (show (↑(i+1 : ℕ) : ℝ) ≤ φ z from le_of_lt hz)
  have hz (z) (h : z ∉ level φ i) : g z = 0 :=
    image_eq_zero_of_notMem_tsupport (mt (@hg.2.1 z) h)
  have hb (z) : g z ∈ Icc (0:ℝ) 1 := ⟨hg₀ z,(le_abs_self _).trans (hg.2.2 z)⟩
  refine ⟨g,hg.1,hb,fun z h => hz z (not_lt.mpr h),h₁,?_⟩
  have hi := hg.1.1.continuous.integrable_of_hasCompactSupport (μ := μ) hg.1.2.1
  have ha : (μ (level φ (i+1))).toReal ≤ ∫ z, g z ∂μ := by
    have hm := (level_open hp (i+1)).measurableSet
    refine (integral_indicator_one (μ := μ) hm).symm.trans_le
      (integral_mono ((integrable_const _).indicator hm) hi ?_)
    intro z
    by_cases h : z ∈ level φ (i+1)
    · rw [indicator_of_mem h,h₁ z h]
      exact le_rfl
    rw [indicator_of_notMem h]
    exact hg₀ z
  exact sub_le_sub (h.bound (level_open hp i) hg) ha

theorem SignedBound.rough (h : SignedBound L T F μ) (hp : IsTest L T φ) (hn : ∀ z, 0 ≤ φ z) :
    |F φ| - (∫ z, φ z ∂μ) ≤ 3*(μ univ).toReal := by
  have : IsFiniteMeasure μ := h.fin
  obtain ⟨M,hM⟩ := hp.2.1.exists_bound_of_continuous hp.1.continuous
  obtain ⟨n,hn'⟩ := exists_nat_gt M
  choose g hg hb h₀ h₁ hd using fun i => h.layer hp i
  let G := ∑ i ∈ Finset.range n, g i
  obtain ⟨hG,he⟩ := h.sum g hg (Finset.range n)
  have hb' (z) : |φ z - G z| ≤ 1 := by
    unfold G
    rw [Finset.sum_apply]

    exact layer_estimate (hn z) (fun i => g i z) (fun i => hb i z)
      (fun i => h₀ i z) (fun i => h₁ i z) n
      ((le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact (hM z).trans hn'.le))
  have ht := test_plus hp (test_neg hG)
  have he' := h.add G (φ + -G) hG ht
  rw [add_comm G,add_assoc,neg_add_cancel,add_zero] at he'
  have hF : |F φ| ≤ |F G| + (μ univ).toReal := by
    rw [he']
    exact (abs_add_le _ _).trans (add_le_add le_rfl
      (h.bound isOpen_univ ⟨ht,subset_univ _,hb'⟩))
  have hi := hp.1.continuous.integrable_of_hasCompactSupport (μ := μ) hp.2.1
  have hj := hG.1.continuous.integrable_of_hasCompactSupport (μ := μ) hG.2.1
  have hi' : |(∫ z, φ z ∂μ) - ∫ z, G z ∂μ| ≤ (μ univ).toReal := by
    rw [← integral_sub hi hj,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono (hi.sub hj).norm (integrable_const (1:ℝ)) ?_).trans_eq ?_)
    · intro z
      change ‖φ z - G z‖ ≤ 1
      rw [Real.norm_eq_abs]
      exact hb' z
    · simp [measureReal_def]
  have hj' : |F G| - (∫ z, G z ∂μ) ≤ (μ univ).toReal := by
    unfold G
    rw [he,show (fun z => (∑ i ∈ Finset.range n, g i) z) =
      (fun z => ∑ i ∈ Finset.range n, g i z) from funext fun z => Finset.sum_apply z _ _,
      integral_finsetSum _ (fun i _ => (hg i).1.continuous.integrable_of_hasCompactSupport
        (hg i).2.1)]
    refine (sub_le_sub (Finset.abs_sum_le_sum_abs _ _) le_rfl).trans ?_
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum (fun i _ => hd i)).trans ?_
    rw [Finset.sum_range_sub' (fun i => (μ (level φ i)).toReal)]
    exact (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (subset_univ _)))
  rw [abs_le] at hi'
  linarith only [hF,hi',hj']

theorem SignedBound.sharp (h : SignedBound L T F μ) (hp : IsTest L T φ)
    (hn : ∀ x, 0 ≤ φ x) : |F φ| ≤ ∫ z, φ z ∂μ := by
  by_contra! hne
  have hpos := sub_pos.mpr hne
  obtain ⟨n,hn'⟩ := exists_nat_gt (3*(μ univ).toReal / (|F φ| - ∫ z, φ z ∂μ))
  have he := h.rough (h.scale hp n).1 (fun x => mul_nonneg (Nat.cast_nonneg _) (hn x))
  rw [(h.scale hp n).2,integral_const_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg n),
    ← mul_sub] at he
  exact (not_le.mpr ((div_lt_iff₀ hpos).mp hn')) he

end Glass.EntropyLocal12

