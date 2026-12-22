import DirGain12
import EntropyDual12

/-! Linear growth of entropy mass uses only the bound on total gain
over a spatial subinterval, independent of the pressure comparison. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal
namespace Glass.JumpSign12
open New12 EntropyLocal12
variable {γ L T : ℝ} {U : Path} {μ : Measure Plane}

theorem entropy_growth (hg : 1 < γ) (hT : 0 < T) (ha : Admissible γ L T U)
    (hc : TimeContinuous L T U)
    (hm : VariationMeasure L T (entField γ U) (1,0) μ) :
    ∀ z ∈ strip L T, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, μ.real (closedBall z r) ≤ C*r := by
  have bound : EntropyBound γ := fun {_ _ _} hL hT hu hc _ hφ hb =>
    entropy_derivative_bound hg hL hT hu hc hφ hb
  obtain ⟨K,hK,hp,hU⟩ := ha.2.1
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn ((entropy_smooth hg).continuousOn.mono hp)
  rintro z ⟨⟨h₀,h₁⟩,⟨h₂,h₃⟩⟩
  refine ⟨8*|M|,by positivity,?_⟩
  have H : 0 < min (min z.1 (T-z.1)) (min z.2 (L-z.2))/2 :=
    half_pos (lt_min (lt_min h₀ (sub_pos.mpr h₁)) (lt_min h₂ (sub_pos.mpr h₃)))
  filter_upwards [Ioo_mem_nhdsGT H] with r hr
  obtain ⟨hr₀,hr₁⟩ := hr
  rw [lt_div_iff₀ (by norm_num : (0:ℝ)<2),lt_min_iff,lt_min_iff,lt_min_iff] at hr₁
  let b := z.2 - 2*r
  have hb : 0 ≤ b := by unfold b; linarith
  have hl : b + 4*r ≤ L := by unfold b; linarith
  have hs : closedBall z r ⊆ cropRect 0 b T (4*r) := by
    intro x hx
    rw [mem_closedBall,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le] at hx
    change x.1 ∈ Ioo 0 (0+T) ∧ x.2 ∈ Ioo b (b+4*r)
    unfold b
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have h := (measure_mono hs).trans (entropy_rect bound ha hc hm le_rfl hb
    (zero_add T).le hl hT (by positivity))
  rw [zero_add] at h
  have hsub : Ioo b (b+4*r) ⊆ Ioo 0 L := Ioo_subset_Ioo hb hl
  have hu : ∀ᵐ x ∂volume.restrict (Ioo b (b+4*r)),
      ‖entropy γ (U T x) - entropy γ (U 0 x)‖ ≤ 2*|M| := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hU T (right_mem_Icc.mpr hT.le)),
      ae_restrict_of_ae_restrict_of_subset hsub (hU 0 (left_mem_Icc.mpr hT.le))] with x h₁ h₂
    exact (norm_sub_le _ _).trans (by linarith only [hM _ h₁,hM _ h₂,le_abs_self M])
  have hi := norm_setIntegral_le_of_norm_le_const_ae (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) hu
  rw [Real.volume_real_Ioo_of_le (by linarith only [hr₀]),add_sub_cancel_left] at hi
  have h' := (le_abs_self _).trans (show |∫ x in Ioo b (b+4*r),
    entropy γ (U T x) - entropy γ (U 0 x)| ≤ 2*|M| * (4*r) from hi)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.trans
    (ENNReal.ofReal_le_ofReal h'))).trans_eq ((ENNReal.toReal_ofReal (by positivity)).trans (by ring))

end Glass.JumpSign12
