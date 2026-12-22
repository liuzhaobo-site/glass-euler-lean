import Paper.Sections.Waiting

/-! Restriction to an earlier open time slab and persistence after arrival. -/
open MeasureTheory Set Filter
namespace Glass

theorem admissible_restrict {γ L T R : ℝ} {U : Path} (ht : T ≤ R)
    (hu : Admissible γ L R U) : Admissible γ L T U := by
  have hsub : strip L T ⊆ strip L R :=
    Set.prod_mono (Ioo_subset_Ioo le_rfl ht) (Subset.refl _)
  have htest {φ : Test} (h : IsTest L T φ) : IsTest L R φ :=
    ⟨h.1,h.2.1,h.2.2.trans hsub⟩
  have he {φ : Test} (h : IsTest L T φ) (E Q : State → ℝ) :
      weak L T U E Q φ = weak L R U E Q φ := by
    have hz (z : ℝ × ℝ) (hz : z ∉ strip L T) : weakFn U E Q φ z = 0 := by
      rw [weakFn, fderiv_of_notMem_tsupport ℝ (mt (@h.2.2 z) hz)]
      simp
    change (∫ z in strip L T, weakFn U E Q φ z) = ∫ z in strip L R, weakFn U E Q φ z
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz' => hz z (mt (@hsub z) hz'))]
  obtain ⟨K,hK,hp,hv⟩ := hu.2.1
  refine ⟨hu.1.mono_measure (Measure.restrict_mono hsub le_rfl),
    ⟨K,hK,hp,fun t ht' => hv t (Icc_subset_Icc le_rfl ht ht')⟩, ?_, ?_⟩
  · intro i φ h
    rw [he h]
    exact hu.2.2.1 i φ (htest h)
  · intro E Q hq φ h hn
    rw [he h]
    exact hu.2.2.2 E Q hq φ (htest h) hn

theorem reach_extend {γ L T R ρ : ℝ} {p q : State} {f : Profile}
    (hg : 1 < γ) (hL : 0 < L) (h : Reach γ L T p ρ f q) (ht : T ≤ R) :
    ∃ U, Admissible γ L R U ∧ Budget L R p ρ U ∧ SliceEq L (U 0) f ∧
      ∀ t ∈ Icc T R, SliceEq L (U t) (const q) := by
  obtain ⟨hT,hq,U,hu,hb,hi,hf⟩ := h
  rcases ht.eq_or_lt with rfl | htr
  · refine ⟨U,hu,hb,hi,fun t ht => ?_⟩
    rwa [le_antisymm ht.2 ht.1]
  refine ⟨waitPath U T q, ?_, wait_budget hb hf hT htr.le, wait_initial hT hi,
    fun t ht => wait_terminal hf ht.1⟩
  have hs := sub_pos.mpr htr
  have hn := near_slice_eq (hb.2 T (right_mem_Icc.mpr hT.le)) hf
  have hc : TimeContinuous L (R-T) (fun _ => const q) := by
    intro t _
    refine ⟨hn.1, ?_⟩
    simp [l1]
    exact tendsto_const_nhds
  have hj := join_admissible hg hT hs hu (constant_admissible hL hs hq) hb.1 hc hf
  rw [show T + (R-T) = R by ring] at hj
  exact hj

end Glass
