import Next.TiltMaximum

open Filter Set Real
open scoped Topology
namespace Glass.Tilt

theorem left_up {x d : ℝ} {f : ℝ → ℝ} (hd : HasDerivAt f d x)
    (hm : ∀ᶠ y in 𝓝[<] x, f y ≤ f x) : 0 ≤ d := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [hm,self_mem_nhdsWithin] with y hy hy'
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr hy) (sub_nonpos.mpr (le_of_lt hy'))

theorem right_down {x d : ℝ} {f : ℝ → ℝ} (hd : HasDerivAt f d x)
    (hm : ∀ᶠ y in 𝓝[>] x, f y ≤ f x) : d ≤ 0 := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  filter_upwards [hm,self_mem_nhdsWithin] with y hy hy'
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (sub_nonneg.mpr (le_of_lt hy'))

theorem pair_max {X : Type} [TopologicalSpace X] {K : Set X} {F : Bool → X → ℝ}
    (hk : IsCompact K) (hc : ∀ i, ContinuousOn (F i) K)
    {i₀ : Bool} {p₀ : X} (hp₀ : p₀ ∈ K) (hpos : 0 < F i₀ p₀) :
    ∃ i p, p ∈ K ∧ 0 < F i p ∧ ∀ j, ∀ z ∈ K, F j z ≤ F i p := by
  obtain ⟨p,hp,hm⟩ := hk.exists_isMaxOn ⟨p₀,hp₀⟩ (show
    ContinuousOn (fun p => max (F false p) (F true p)) K from (hc false).sup (hc true))
  obtain ⟨i,hi⟩ : ∃ i, max (F false p) (F true p) = F i p := by
    rcases le_total (F false p) (F true p) with h|h
    · exact ⟨true,max_eq_right h⟩
    · exact ⟨false,max_eq_left h⟩
  have hm' (j) (z) (hz : z ∈ K) : F j z ≤ F i p := by
    rw [← hi]
    refine le_trans ?_ (hm hz)
    cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact ⟨i,p,hp,hpos.trans_le (hm' i₀ p₀ hp₀),hm'⟩

end Glass.Tilt
