import DirMass12

/-! Positive distributions and smooth truncations of their nonnegative
test functions. The compact support is always inside the open strip. -/
noncomputable section
open Set MeasureTheory Function
open scoped ENNReal
namespace Glass.EntropyLocal12

structure PosTest (L T : ℝ) (F : Test → ℝ) (μ : Measure Plane) : Prop where
  add : TestAdd L T F
  pos : ∀ φ, IsTest L T φ → (∀ x, 0 ≤ φ x) → 0 ≤ F φ
  fin : IsFiniteMeasure μ
  eq : ∀ s, IsOpen s → μ s = mass L T F s

variable {L T : ℝ} {F : Test → ℝ} {μ : Measure Plane} {φ ψ : Test}

theorem test_plus (hp : IsTest L T φ) (hq : IsTest L T ψ) : IsTest L T (φ+ψ) :=
  ⟨hp.1.add hq.1,hp.2.1.add hq.2.1,
    (tsupport_add φ ψ).trans (union_subset hp.2.2 hq.2.2)⟩

theorem test_neg (hp : IsTest L T φ) : IsTest L T (-φ) :=
  ⟨hp.1.neg,hp.2.1.neg,by rw [tsupport_neg]; exact hp.2.2⟩

theorem PosTest.mono (h : PosTest L T F μ)
    (hp : IsTest L T φ) (hq : IsTest L T ψ) (he : ∀ z, φ z ≤ ψ z) : F φ ≤ F ψ := by
  have ht := test_plus hq (test_neg hp)
  have he' := h.add φ (ψ + -φ) hp ht
  rw [add_comm φ,add_assoc,neg_add_cancel,add_zero] at he'
  exact (le_add_of_nonneg_right (h.pos _ ht (fun z => by
    simp only [Pi.add_apply,Pi.neg_apply,← sub_eq_add_neg]
    exact sub_nonneg.mpr (he z)))).trans_eq he'.symm

theorem PosTest.sum {ι : Type} (h : PosTest L T F μ) (u : ι → Test)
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

theorem cutoff_test {K s : Set Plane} (hs : IsOpen s) (hK : IsCompact K)
    (hk : K ⊆ s) (hl : s ⊆ strip L T) :
    ∃ θ, UnitTest L T s θ ∧ (∀ z, 0 ≤ θ z) ∧ ∀ z ∈ K, θ z = 1 := by
  obtain ⟨V,hV,hkv,hc⟩ := normal_exists_closure_subset hK.isClosed hs hk
  obtain ⟨θ,hd,hr,he,h₁⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    hV hK.isClosed hkv
  have ht : tsupport θ ⊆ s := by rw [tsupport,he]; exact hc
  refine ⟨θ,⟨⟨hd,(isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (isClosed_tsupport _) ((ht.trans hl).trans
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)),ht.trans hl⟩,ht,?_⟩,
    fun z => (hr (mem_range_self z)).1,fun z hz => (h₁ z).mp hz⟩
  intro z
  exact (abs_of_nonneg (hr (mem_range_self z)).1).trans_le (hr (mem_range_self z)).2

def level (φ : Test) (i : ℕ) := {z | (i:ℝ) < φ z}

theorem level_open (hp : IsTest L T φ) (i : ℕ) : IsOpen (level φ i) :=
  isOpen_lt continuous_const hp.1.continuous

theorem level_sub (i : ℕ) : level φ i ⊆ tsupport φ :=
  fun _ h => subset_closure (show _ ≠ (0:ℝ) from (lt_of_le_of_lt (Nat.cast_nonneg i) h).ne')

theorem PosTest.step (h : PosTest L T F μ) (hp : IsTest L T φ) (i : ℕ) :
    ∃ g : Test, UnitTest L T (level φ i) g ∧ (∀ z, 0 ≤ g z) ∧
      (∀ z ∈ level φ (i+1), g z = 1) ∧
      (μ (level φ (i+1))).toReal ≤ F g ∧ F g ≤ (μ (level φ i)).toReal := by
  have : IsFiniteMeasure μ := h.fin
  let K := {z | (↑(i+1 : ℕ) : ℝ) ≤ φ z}
  have hk : K ⊆ level φ i := fun z hz =>
    lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self i) (show _ ≤ φ z from hz)
  have hK : IsCompact K := hp.2.1.of_isClosed_subset
    (isClosed_le continuous_const hp.1.continuous) (hk.trans (level_sub _))
  obtain ⟨g,hg,hg₀,hg₁⟩ := cutoff_test (level_open hp i) hK hk ((level_sub _).trans hp.2.2)
  have h₁ (z) (hz : z ∈ level φ (i+1)) : g z = 1 := hg₁ z (show (↑(i+1 : ℕ) : ℝ) ≤ φ z from le_of_lt hz)
  refine ⟨g,hg,hg₀,h₁,?_,?_⟩
  · rw [← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (h.pos g hg.1 hg₀),
      h.eq _ (level_open hp _)]
    refine iSup_le fun p => ENNReal.ofReal_le_ofReal (h.mono p.property.1 hg.1 ?_)
    intro z
    by_cases hz : z ∈ level φ (i+1)
    · rw [h₁ z hz]
      exact (le_abs_self _).trans (p.property.2.2 z)
    rw [image_eq_zero_of_notMem_tsupport (mt (@p.property.2.1 z) hz)]
    exact hg₀ z
  rw [← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _),h.eq _ (level_open hp _)]
  exact mass_test _ hg

end Glass.EntropyLocal12
