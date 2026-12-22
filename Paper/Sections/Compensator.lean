import Paper.Sections.Bootstrap

/-! §8.5. The signed compensator balance evolves with gains proportional
to its positive part, and a nonnegative charge. -/
noncomputable section
open Real Set MeasureTheory
namespace Glass
variable {s H : ℝ} {m r G D : ℝ → ℝ}

/-- A nonpositive signed balance cannot recover. The coefficient may merely
be integrable and there is no smallness assumption on its integral. -/
theorem balance_comparison (hs : s ≤ H)
    (hm : AbsolutelyContinuousOnInterval m s H)
    (hr : IntervalIntegrable r volume s H)
    (hd : ∀ᵐ t ∂volume.restrict (Icc s H), deriv m t ≤ r t * max (m t) 0)
    : m H ≤ exp (∫ t in s..H, ({x | 0 < m x}.indicator r) t) * m s := by
  let E := Icc s H ∩ {x | 0 < m x}
  have hE : MeasurableSet E := by
    have hc := hm.continuousOn
    rw [uIcc_of_le hs] at hc
    have ht := (hc.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_Iic (a := (0:ℝ)))).measurableSet
    have eq : E = Icc s H \ (Icc s H ∩ m ⁻¹' Iic 0) := by
      ext x
      simp [E]
    rw [eq]
    exact measurableSet_Icc.diff ht
  let a := E.indicator r
  have hi : IntervalIntegrable a volume s H :=
    ⟨hr.1.indicator hE,hr.2.indicator hE⟩
  let b := fun x => deriv m x - a x * m x
  have hv := mass_variation (b := b) hm hi (Filter.Eventually.of_forall
    fun x _ => by dsimp [b]; ring)
  have hn : (∫ t in s..H, exp (∫ y in t..H, a y) * b t) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hs]
    apply integral_nonpos_of_ae
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hd] with t ht hmem
    have ht' := Ioc_subset_Icc_self hmem
    apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    apply sub_nonpos.mpr
    apply (ht ht').trans
    by_cases hp : 0 < m t
    · rw [max_eq_left hp.le,show a t = r t from indicator_of_mem (show t ∈ E from ⟨ht',hp⟩) r]
    · rw [max_eq_right (le_of_not_gt hp),show a t = 0 from
        indicator_of_notMem (show t ∉ E from fun h => hp h.2) r,zero_mul,mul_zero]
  have eq : (∫ t in s..H, ({x | 0 < m x}.indicator r) t) = ∫ t in s..H, a t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs]
    intro t ht
    simp [a,E,Set.indicator,ht]
  rw [eq]
  exact hv.le.trans (add_le_of_nonpos_right hn)

/-- The positive-part update in (8.8) implies terminal cancellation,
nonnegativity at every time, and the bound by future charges. -/
theorem compensator_fixed (hH : 0 ≤ H)
    (hm : AbsolutelyContinuousOnInterval m 0 H)
    (hr : IntervalIntegrable r volume 0 H)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 H), deriv m t ≤ r t * max (m t) 0)
    (hg : MonotoneOn G (Icc 0 H))
    (hb : ∀ t ∈ Icc 0 H, m t = m 0 + G t - D t)
    (hf : m 0 = max (D H - G H) 0) :
    m H = 0 ∧ ∀ s ∈ Icc 0 H, max (m s) 0 = m s ∧ m s ∈ Icc 0 (D H - D s) := by
  have h1 := hb H (right_mem_Icc.mpr hH)
  have hend : m H = 0 := by
    rcases le_total 0 (D H - G H) with ha|ha
    · rw [max_eq_left ha] at hf
      linarith
    · rw [max_eq_right ha] at hf
      have hl := balance_comparison hH hm hr hd
      rw [hf,mul_zero] at hl
      linarith
  refine ⟨hend,?_⟩
  intro t ht
  have sub : uIcc t H ⊆ uIcc 0 H := by
    rw [uIcc_of_le hH,uIcc_of_le ht.2]
    exact Icc_subset_Icc ht.1 le_rfl
  have hw := balance_comparison ht.2 (hm.mono sub) (hr.mono_set sub)
    (hd.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc ht.1 le_rfl) le_rfl)))
  rw [hend] at hw
  have hpos := nonneg_of_mul_nonneg_right hw (exp_pos _)
  exact ⟨max_eq_left hpos, hpos, by linarith [hb t ht,hg ht (right_mem_Icc.mpr hH) ht.2]⟩

end Glass

