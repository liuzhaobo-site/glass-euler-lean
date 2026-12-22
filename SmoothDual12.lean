import Paper.Sections.SpatialTest
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! The integral of the absolute value is detected by smooth compactly
supported tests bounded by one. Compact subsets of both sign regions
miss only summably small sets. -/
noncomputable section
open Set MeasureTheory Filter Function
open scoped Topology ENNReal

namespace Glass.EntropyLocal12
variable {L T J : ℝ} {f : Test}

private theorem compact_approx {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    (h : A ⊆ strip L T) :
    ∃ K : ℕ → Set (ℝ × ℝ), (∀ n, K n ⊆ A ∧ IsCompact (K n)) ∧
      ∀ᵐ z ∂volume.restrict (strip L T), z ∈ A → ∀ᶠ n in atTop, z ∈ K n := by
  obtain ⟨δ,hδ,hδ'⟩ := ENNReal.exists_pos_sum_of_countable' ENNReal.top_ne_zero ℕ
  have hfin : volume A ≠ ∞ := ne_top_of_le_ne_top
    ((isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)
    (measure_mono (h.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)))
  choose K hk hc he using fun n => hA.exists_isCompact_sdiff_lt hfin (hδ n).ne'
  have hsum : (∑' n, volume (A \ K n)) ≠ ∞ :=
    ((ENNReal.tsum_le_tsum (fun n => (he n).le)).trans_lt hδ').ne
  refine ⟨K,fun n => ⟨hk n,hc n⟩,ae_restrict_of_ae ?_⟩
  filter_upwards [ae_eventually_notMem hsum] with z hz
  exact fun h => hz.mono (fun n hn => Classical.byContradiction fun h' => hn ⟨h,h'⟩)

private theorem sign_test {P N : Set (ℝ × ℝ)}
    (hp : P ⊆ strip L T) (hn : N ⊆ strip L T)
    (hP : IsCompact P) (hN : IsCompact N) (hd : Disjoint P N) :
    ∃ φ : Test, IsTest L T φ ∧ (∀ z, |φ z| ≤ 1) ∧
      (∀ z ∈ P, φ z = 1) ∧ (∀ z ∈ N, φ z = -1) := by
  obtain ⟨V,hV,hsub,hcl⟩ := normal_exists_closure_subset (hP.union hN).isClosed
    (isOpen_Ioo.prod isOpen_Ioo) (union_subset hp hn)
  have hp' : P ⊆ V \ N := fun _ h => ⟨hsub (.inl h),disjoint_left.mp hd h⟩
  have hn' : N ⊆ V \ P := fun _ h => ⟨hsub (.inr h),disjoint_left.mp hd.symm h⟩
  obtain ⟨g,hg,rg,sg,eg⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (hV.sdiff hN.isClosed) hP.isClosed hp'
  obtain ⟨k,hk,rk,sk,ek⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (hV.sdiff hP.isClosed) hN.isClosed hn'
  have hz (z) (h : z ∉ V \ N) : g z = 0 := notMem_support.mp (by rwa [sg])
  have hz' (z) (h : z ∉ V \ P) : k z = 0 := notMem_support.mp (by rwa [sk])
  have ht : tsupport (fun z => g z - k z) ⊆ strip L T := by
    refine (closure_mono ?_).trans hcl
    intro z h
    by_contra hv
    exact h (by change g z - k z = 0; rw [hz z (fun a => hv a.1),hz' z (fun a => hv a.1),sub_zero])
  refine ⟨fun z => g z - k z,⟨hg.sub hk,
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport _)
      (ht.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)),ht⟩,?_,?_,?_⟩
  · intro z
    obtain ⟨g₁,g₂⟩ := rg (mem_range_self z)
    obtain ⟨k₁,k₂⟩ := rk (mem_range_self z)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro z h
    change g z - k z = 1
    rw [(eg z).mp h,hz' z (fun a => a.2 h),sub_zero]
  · intro z h
    change g z - k z = -1
    rw [(ek z).mp h,hz z (fun a => a.2 h),zero_sub]

theorem smooth_dual (hf : IntegrableOn f (strip L T))
    (h : ∀ φ, IsTest L T φ → (∀ z, |φ z| ≤ 1) →
      (∫ z in strip L T, f z * φ z) ≤ J) :
    (∫ z in strip L T, |f z|) ≤ J := by
  let g := hf.aestronglyMeasurable.mk f
  have hg : Measurable g := hf.aestronglyMeasurable.measurable_mk
  have he : f =ᵐ[volume.restrict (strip L T)] g := hf.aestronglyMeasurable.ae_eq_mk
  have hs : MeasurableSet (strip L T) := measurableSet_Ioo.prod measurableSet_Ioo
  have hm0 : Measurable (fun _ : ℝ × ℝ => (0:ℝ)) := measurable_const
  obtain ⟨P,hP,hP'⟩ := compact_approx (hs.inter (measurableSet_le hm0 hg))
    inter_subset_left
  obtain ⟨N,hN,hN'⟩ := compact_approx (hs.inter (measurableSet_lt hg hm0))
    inter_subset_left
  choose φ ht hb hp hn using fun n => sign_test
    ((hP n).1.trans inter_subset_left) ((hN n).1.trans inter_subset_left)
    (hP n).2 (hN n).2 (disjoint_left.mpr fun _ p q => not_lt.mpr
      (show (0:ℝ) ≤ _ from ((hP n).1 p).2) ((hN n).1 q).2)
  have lim : Tendsto (fun n => ∫ z in strip L T, f z * φ n z) atTop
      (𝓝 (∫ z in strip L T, |f z|)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
      (fun n => hf.aestronglyMeasurable.mul (ht n).1.continuous.aestronglyMeasurable)
      hf.norm ?_ ?_
    · intro n
      filter_upwards with z
      rw [norm_mul,Real.norm_eq_abs (φ n z)]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb n z)
    filter_upwards [he,hP',hN',ae_restrict_mem hs] with z hz h₁ h₂ hm
    apply tendsto_const_nhds.congr'
    rcases le_or_gt 0 (g z) with h₀ | h₀
    · filter_upwards [h₁ ⟨hm,h₀⟩] with n hn'
      rw [hz,hp n z hn',mul_one,abs_of_nonneg h₀]
    · filter_upwards [h₂ ⟨hm,h₀⟩] with n hn'
      rw [hz,hn n z hn',mul_neg_one,abs_of_neg h₀]
  exact le_of_tendsto lim (Eventually.of_forall fun n => h _ (ht n) (hb n))

end Glass.EntropyLocal12
