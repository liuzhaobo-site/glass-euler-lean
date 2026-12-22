import TraceVelocity12
import Paper.Sections.MeanLaw
import Paper.Sections.EntropyPair

/-! The mean crossing a jump is close to the linear segment. The
Rankine–Hugoniot relation makes the integral on this segment exact. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass.JumpSign12

variable {L t x y h ε δ a b γ ρ s : ℝ} {u v p : State} {f : Profile}

def bridge (x h : ℝ) (u v : State) (y : ℝ) : State :=
  h⁻¹ • ((x-y) • u + (y+h-x) • v)

theorem bridge_inside (hh : 0 < h) (hu : u ∈ closedBall p ρ) (hv : v ∈ closedBall p ρ)
    (hy : y ∈ Icc (x-h) x) : bridge x h u v y ∈ closedBall p ρ := by
  unfold bridge
  rw [smul_add,smul_smul,smul_smul]
  exact convex_closedBall p ρ hu hv
    (mul_nonneg (inv_pos.mpr hh).le (sub_nonneg.mpr hy.2))
    (mul_nonneg (inv_pos.mpr hh).le (sub_nonneg.mpr (by linarith only [hy.1])))
    (by rw [← mul_add,show x-y+(y+h-x) = h by ring,inv_mul_cancel₀ hh.ne'])

theorem bridge_deriv (x h : ℝ) (u v : State) (y : ℝ) :
    HasDerivAt (bridge x h u v) (h⁻¹ • (v-u)) y := by
  have h₁ := (((hasDerivAt_id' y).const_sub x).smul_const u).add
    ((((hasDerivAt_id' y).add_const h).sub_const x).smul_const v)
  simpa only [neg_one_smul,one_smul,neg_add_eq_sub] using! h₁.const_smul h⁻¹

theorem short_mean {c : State} (hxy : x ≤ y)
    (hf : IntegrableOn f (Ioo x y))
    (he : ∀ᵐ z ∂volume.restrict (Ioo x y), ‖f z - c‖ ≤ ε) :
    ‖(∫ z in x..y, f z) - (y-x) • c‖ ≤ ε * (y-x) := by
  have : IsFiniteMeasure (volume.restrict (Ioo x y)) := by infer_instance
  have h₁ := norm_setIntegral_le_of_norm_le_const_ae
    (f := fun z => f z - c) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) he
  rw [integral_sub hf.integrable (integrable_const c),setIntegral_const,
    Real.volume_real_Ioo_of_le hxy] at h₁
  rw [intervalIntegral.integral_of_le hxy,integral_Ioc_eq_integral_Ioo]
  exact h₁

theorem mean_bridge (hh : 0 < h) (hy : y ∈ Ioo (x-h) x)
    (hy' : y ∈ Ioo a (b-h)) (ha : 0 ≤ a) (hb : b ≤ L)
    (hf : Integrable f (dx L)) (hs : SplitAt L a b ε u v f x) :
    ‖rightMean h f y - bridge x h u v y‖ ≤ ε := by
  have h₁ : y < x := hy.2
  have h₂ : x < y+h := by linarith only [hy.1]
  have h₃ := ha.trans hy'.1.le
  have h₄ : y+h ≤ L := by linarith only [hb,hy'.2]
  have hleft : Ioo y x ⊆ Ioo 0 L := Ioo_subset_Ioo h₃ (h₂.le.trans h₄)
  have hright : Ioo x (y+h) ⊆ Ioo 0 L := Ioo_subset_Ioo (h₃.trans h₁.le) h₄
  have hfi : IntegrableOn f (Ioo 0 L) := hf
  have hl := hfi.mono_set hleft
  have hr := hfi.mono_set hright
  have hg : ∀ᵐ z ∂volume.restrict (Ioo y x), ‖f z - u‖ ≤ ε := by
    filter_upwards [ae_mono (Measure.restrict_mono hleft le_rfl) hs.2,
      ae_restrict_mem measurableSet_Ioo] with z hz hz'
    exact (hz ⟨hy'.1.trans hz'.1,hz'.2.trans hs.1.2⟩).1 hz'.2
  have hj : ∀ᵐ z ∂volume.restrict (Ioo x (y+h)), ‖f z - v‖ ≤ ε := by
    filter_upwards [ae_mono (Measure.restrict_mono hright le_rfl) hs.2,
      ae_restrict_mem measurableSet_Ioo] with z hz hz'
    exact (hz ⟨hs.1.1.trans hz'.1,hz'.2.trans (by linarith only [hy'.2])⟩).2 hz'.1
  rw [rightMean_interval hh.le,bridge,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hh).le,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le h₁.le).mpr hl)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le h₂.le).mpr hr),
    add_sub_add_comm,inv_mul_le_iff₀ hh]
  exact (norm_add_le _ _).trans ((add_le_add (short_mean h₁.le hl hg)
    (short_mean h₂.le hr hj)).trans_eq (by ring))

def kernel (γ : ℝ) (w u v : State) :=
  fderiv ℝ (entropy γ) w (flux γ u - flux γ v)

theorem kernel_continuous (hg : 1 < γ)
    (hk : closedBall p ρ ⊆ {w | Physical γ w}) :
    ContinuousOn (fun z : State × State × State => kernel γ z.1 z.2.1 z.2.2)
      (closedBall p ρ ×ˢ closedBall p ρ ×ˢ closedBall p ρ) := by
  have hd' : ContDiffOn ℝ 1 (fderiv ℝ (entropy γ)) {w | Physical γ w} :=
    (entropy_smooth hg).fderiv_of_isOpen (physical_open hg) (by decide)
  have hd := hd'.continuousOn.mono hk
  have hf := (flux_smooth γ).continuousOn.mono hk
  exact (hd.comp continuousOn_fst (fun _ h => h.1)).clm_apply
    ((hf.comp (continuous_fst.comp continuous_snd).continuousOn (fun _ h => h.2.1)).sub
     (hf.comp (continuous_snd.comp continuous_snd).continuousOn (fun _ h => h.2.2)))

theorem bridge_integral (hg : 1 < γ) (hk : closedBall p ρ ⊆ {w | Physical γ w})
    (hu : u ∈ closedBall p ρ) (hv : v ∈ closedBall p ρ) (hh : 0 < h)
    (hr : s • (v-u) = flux γ v - flux γ u) (x : ℝ) :
    let K := fun y => kernel γ (bridge x h u v y) u v
    IntegrableOn K (Ioo (x-h) x) ∧
    (∫ y in Ioo (x-h) x, h⁻¹ * K y) = -s * (entropy γ v - entropy γ u) := by
  intro K
  have hle : x-h ≤ x := sub_le_self _ hh.le
  have hc : ContinuousOn K (Icc (x-h) x) := by
    have hm : Continuous (bridge x h u v) := by unfold bridge; fun_prop
    exact (kernel_continuous hg hk).comp
      (hm.prodMk (continuous_const.prodMk continuous_const)).continuousOn
      (fun _ hy => ⟨bridge_inside hh hu hv hy,hu,hv⟩)
  have hi : IntegrableOn K (Ioo (x-h) x) :=
    (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  refine ⟨hi,?_⟩
  let G := fun y => -s * entropy γ (bridge x h u v y)
  have hd (y : ℝ) (hy : y ∈ uIcc (x-h) x) : HasDerivAt G (h⁻¹ * K y) y := by
    rw [uIcc_of_le hle] at hy
    have hs := (entropy_smooth hg).differentiableOn (by decide) _ (hk (bridge_inside hh hu hv hy))
    have ht := hs.differentiableAt ((physical_open hg).mem_nhds (hk (bridge_inside hh hu hv hy)))
    have he := (ht.hasFDerivAt.comp_hasDerivAt y (bridge_deriv x h u v y)).const_mul (-s)
    unfold K kernel
    have hf : flux γ u - flux γ v = -(s • (v-u)) := by rw [hr,neg_sub]
    rw [hf,map_neg,map_smul,smul_eq_mul]
    rw [map_smul,smul_eq_mul] at he
    convert he using 1
    · rfl
    · ring
  have hL : bridge x h u v (x-h) = u := by
    simp only [bridge,sub_sub_cancel,sub_add_cancel,sub_self,zero_smul,add_zero,inv_smul_smul₀ hh.ne']
  have hR : bridge x h u v x = v := by
    simp only [bridge,sub_self,zero_smul,zero_add,add_sub_cancel_left,inv_smul_smul₀ hh.ne']
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mpr (hi.const_mul _))]
  unfold G
  rw [hR,hL,mul_sub]

end Glass.JumpSign12
