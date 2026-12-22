import Conserved12
import Paper.Sections.PhysicalCriterion

/-! Time integration of the entropy of spatial right averages for a
conserved solution. The endpoints may be the boundary times. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff
namespace Glass.JumpSign12
variable {γ L T ρ h s t : ℝ} {p : State} {U : Path} {ψ : ℝ → ℝ}

def rate (γ L : ℝ) (U : Path) (ψ : ℝ → ℝ) (h t : ℝ) :=
  ∫ x, ψ x * fderiv ℝ (entropy γ) (rightMean h (U t) x)
    (meanSlope γ h U t x) ∂dx (L-h)

def meanValue (γ L : ℝ) (U : Path) (ψ : ℝ → ℝ) (h t : ℝ) :=
  ∫ x, ψ x * entropy γ (rightMean h (U t) x) ∂dx (L-h)

theorem entropy_segment {F v : ℝ → State} (hT : 0 < T) (hg : 1 < γ)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t)
    (hac : AbsolutelyContinuousOnInterval F 0 T) (hk : ∀ u ∈ Icc 0 T, Physical γ (F u))
    (hv : ∀ᵐ u ∂dx T, HasDerivAt F (v u) u) :
    entropy γ (F t) - entropy γ (F s) =
      ∫ u in Ioo s t, fderiv ℝ (entropy γ) (F u) (v u) := by
  have hK : IsCompact (F '' uIcc 0 T) := isCompact_uIcc.image_of_continuousOn hac.continuousOn
  have hsub : F '' uIcc 0 T ⊆ {u | Physical γ u} := by
    rw [uIcc_of_le hT.le]
    exact image_subset_iff.mpr fun u hu => hk u hu
  have hd : ContDiffOn ℝ 1 (entropy γ) {u | Physical γ u} :=
    (entropy_smooth hg).of_le (by decide)
  obtain ⟨C,hC⟩ := ((hd.locallyLipschitzOn (physical_convex hg)).mono
    hsub).exists_lipschitzOnWith_of_compact hK
  have ha : AbsolutelyContinuousOnInterval (entropy γ ∘ F) s t :=
    (hC.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hac).mono
      (by rw [uIcc_of_le hst,uIcc_of_le hT.le]; exact Icc_subset_Icc hs.1 ht.2)
  have he : deriv (entropy γ ∘ F) =ᵐ[volume.restrict (Ioo s t)]
      (fun u => fderiv ℝ (entropy γ) (F u) (v u)) := by
    have hst' := Ioo_subset_Ioo hs.1 ht.2
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hst' hv,
      ae_restrict_mem measurableSet_Ioo] with u hu h₀
    have hd' := (hd.contDiffAt ((physical_open hg).mem_nhds
      (hk u (Ioo_subset_Icc_self (hst' h₀))))).differentiableAt one_ne_zero
    exact (hd'.hasFDerivAt.comp_hasDerivAt u hu).deriv
  rw [← integral_congr_ae he, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hst, ha.integral_deriv_eq_sub]
  rfl

theorem ball_slice (hr : 0 < ρ) (hb : Budget L T p ρ U) (ht : t ∈ Icc 0 T) :
    ∀ᵐ x ∂dx L, U t x ∈ closedBall p ρ := by
  simpa only [mem_closedBall,dist_eq_norm] using near_ae hr.le (hb.2 t ht)

theorem rate_time (hg : 1 < γ) (hT : 0 < T) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Budget L T p ρ U)
    (hu : Conserved γ L T U) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t)
    (hψ : Continuous ψ) (hh : 0 < h) (hl : h < L) :
    IntegrableOn (rate γ L U ψ h) (Ioo s t) ∧
    (∫ u in Ioo s t, rate γ L U ψ h u) =
      meanValue γ L U ψ h t - meanValue γ L U ψ h s := by
  have hx (u) (hu : u ∈ Icc 0 T) (x) (hx : x ∈ Ioo 0 (L-h)) :
      rightMean h (U u) x ∈ closedBall p ρ :=
    mean_range hh hl (hb.2 _ hu).1 (ball_slice hr hb hu)
      (by rw [uIcc_of_le (sub_nonneg.mpr hl.le)]; exact Ioo_subset_Icc_self hx)
  have hI (u) (hu : u ∈ Icc 0 T) :=
    mean_trace_integrable hg hk hh hl (hb.2 u hu).1 (ball_slice hr hb hu) hψ
  have hi := (Conserved.meanStrip_integrable hg hT hh hl hu hb.1
    (isCompact_closedBall p ρ) hk hx hψ).mono_set
      (Set.prod_mono (Ioo_subset_Ioo hs.1 ht.2) (Subset.refl _))
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  refine ⟨hi.integral_prod_left,?_⟩
  have ha := Conserved.mean_evolution hg (hh.trans hl) hT hh hu hb.1
  unfold meanValue
  rw [← integral_sub (hI _ ht) (hI _ hs)]
  unfold rate dx
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [ha,ae_restrict_mem measurableSet_Ioo] with x hxx hx'
  have he := entropy_segment (v := fun u => meanSlope γ h U u x) hT hg hs ht hst
    hxx.1 (fun u hm => hk (hx u hm x hx')) hxx.2
  simp only [Pi.sub_apply,← mul_sub]
  rw [he,integral_const_mul]

theorem rate_bound (hg : 1 < γ) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Budget L T p ρ U)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    ∃ B : ℝ, ∀ h : ℝ, 0 < h → h < L → ∀ t ∈ Icc 0 T, ‖rate γ L U ψ h t‖ ≤ B := by
  obtain ⟨C,_,hs⟩ := slope_control hg hk
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuous hψ
  obtain ⟨M,hM,hder⟩ := meanDS_bounds hg hk
  refine ⟨|A| * (M * (C*ρ)),?_⟩
  intro h hh hl t ht
  obtain ⟨hi,he⟩ := hs L h hr hh hl U t (hb.2 t ht)
  have hd := hder L h hh hl _ (hb.2 t ht).1 (ball_slice hr hb ht)
  unfold rate
  refine (norm_integral_le_of_norm_le (g := fun x => |A| * (M * ‖meanSlope γ h U t x‖))
    ((hi.norm.const_mul M).const_mul |A|) ?_).trans ?_
  · filter_upwards [hd] with x hx
    rw [norm_mul]
    exact mul_le_mul ((hA x).trans (le_abs_self _))
      (((meanDS γ h (U t) x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hx.1 (norm_nonneg _))) (norm_nonneg _) (abs_nonneg _)
  rw [integral_const_mul,integral_const_mul]
  gcongr

end Glass.JumpSign12
