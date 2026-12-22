import Mass12

-- Glass_Euler_Submission.tex 589–604 (5.18).
-- FTC argument adapted from Glass.slow_pass_ac, now on an active interval.
noncomputable section
open Glass Set MeasureTheory Filter
namespace Recheck21
variable {φ X Y : ℝ → ℝ} {a b r s : ℝ}

theorem pass_on_support (hH : a ≤ b)
    (hc : Continuous φ) (hn : ∀ x, 0 ≤ φ x) (hp : (∫ x, φ x) = 1)
    (hX : AbsolutelyContinuousOnInterval X a b)
    (hv : ∀ᵐ t ∂volume.restrict (Ioo a b), deriv X t ≤ 3)
    (hord : X a ≤ X b) (hsub : Function.support φ ⊆ Icc (X a) (X b)) :
    (1:ℝ)/3 ≤ ∫ t in Ioo a b, φ (X t) := by
  let K : ℝ := 3
  have hK : 0 < K := by norm_num [K]
  have hmass : (∫ x in X a..X b, φ x) = 1 := by
    rw [intervalIntegral.integral_of_le hord, ← integral_Icc_eq_integral_Ioc,
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx => not_ne_iff.mp fun h => hx (hsub h))]
    exact hp
  let A := fun y => ∫ x in X a..y, φ x
  have hA (x : ℝ) : HasDerivAt A (φ x) x := (hc.integral_hasStrictDerivAt _ _).hasDerivAt
  have hcomp : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub
  obtain ⟨B,hB⟩ := hcomp.exists_bound_of_continuous hc
  have hLip : LipschitzWith ⟨B,(norm_nonneg _).trans (hB 0)⟩ A := by
    refine lipschitzWith_of_nnnorm_deriv_le (fun x => (hA x).differentiableAt) ?_
    intro x
    rw [(hA x).deriv]
    exact hB x
  have hd := hLip.comp_absolutelyContinuousOnInterval hX
  have hle : deriv (A ∘ X) ≤ᵐ[volume.restrict (Ioo a b)] fun t => K * φ (X t) := by
    filter_upwards [hv,ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hX.ae_differentiableAt]
      with t ht ht' hx
    rw [uIcc_of_le hH] at hx
    rw [((hA _).comp t (hx (Ioo_subset_Icc_self ht')).hasDerivAt).deriv,mul_comm]
    exact mul_le_mul_of_nonneg_right ht (hn _)
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hH).mp hd.intervalIntegrable_deriv
  have hXc := hX.continuousOn
  rw [uIcc_of_le hH] at hXc
  have hj := (hc.comp_continuousOn hXc).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    (μ := volume)
  have h := integral_mono_ae hi (hj.const_mul K) hle
  rw [← integral_Ioc_eq_integral_Ioo (f := deriv (A ∘ X)),
    ← intervalIntegral.integral_of_le hH,hd.integral_deriv_eq_sub,integral_const_mul] at h
  rw [div_le_iff₀ hK,mul_comm]
  simpa only [Function.comp_apply,A,hmass,intervalIntegral.integral_same,sub_zero] using h


theorem crossing (hφ : IsLeafKernel φ) (hH : a ≤ b) (hr : 0 < r) (hs : 0 < s)
    (hx : AbsolutelyContinuousOnInterval X a b) (hy : AbsolutelyContinuousOnInterval Y a b)
    (hm : MonotoneOn (fun t => X t - Y t) (Icc a b))
    (hv : ∀ᵐ t ∂volume.restrict (Ioo a b), deriv (fun u => X u - Y u) t ≤ 3)
    (cover : ∀ v ∈ tsupport φ, ∀ w ∈ tsupport φ,
      ∃ t ∈ Icc a b, X t - Y t = s*v-r*w) :
    (1:ℝ)/3 ≤ ∫ t in a..b, ∫ x : ℝ, leafShape φ r (x-X t) * leafShape φ s (x-Y t) := by
  have he (t : ℝ) :
      (∫ x : ℝ, leafShape φ r (x-X t) * leafShape φ s (x-Y t)) =
        overlapDensity (leafShape φ s) (leafShape φ r) (X t-Y t) := by
    rw [← overlapDensity_translate]
    apply integral_congr_ae
    exact ae_of_all _ fun _ => mul_comm _ _
  have hc := overlapDensity_continuous (leafShape_smooth hφ s).continuous (leafShape_compact hφ hs)
    (leafShape_smooth hφ r).continuous (leafShape_compact hφ hr)
  have hi := overlapDensity_integral (leafShape_smooth hφ s).continuous (leafShape_compact hφ hs)
    (leafShape_smooth hφ r).continuous (leafShape_compact hφ hr)
    (leafShape_integral hφ hs) (leafShape_integral hφ hr)

  simp_rw [he]
  rw [intervalIntegral.integral_of_le hH,integral_Ioc_eq_integral_Ioo]
  have ma := left_mem_Icc.mpr hH
  have mb := right_mem_Icc.mpr hH
  refine pass_on_support hH hc
    (overlapDensity_nonneg (leafShape_nonneg hφ hs) (leafShape_nonneg hφ hr)) hi
    (hx.sub hy) hv (hm ma mb hH) ?_
  intro d hd
  obtain ⟨x,hx'⟩ : ∃ x, leafShape φ s x * leafShape φ r (x-d) ≠ 0 := by
    by_contra! ho
    exact hd (by simp [overlapDensity,ho])
  unfold leafShape at hx'
  obtain ⟨t,ht,heq⟩ := cover (x/s) (subset_tsupport φ
    (right_ne_zero_of_mul (left_ne_zero_of_mul hx'))) ((x-d)/r)
    (subset_tsupport φ (right_ne_zero_of_mul (right_ne_zero_of_mul hx')))
  have eq : d = X t - Y t := by rw [heq]; field_simp; ring
  rw [eq]
  exact ⟨hm ma ht ht.1, hm ht mb ht.2⟩


theorem crossing_down (hφ : IsLeafKernel φ) (hH : a ≤ b) (hr : 0 < r) (hs : 0 < s)
    (hx : AbsolutelyContinuousOnInterval X a b) (hy : AbsolutelyContinuousOnInterval Y a b)
    (hm : AntitoneOn (fun t => X t - Y t) (Icc a b))
    (hv : ∀ᵐ t ∂volume.restrict (Ioo a b), deriv (fun u => Y u - X u) t ≤ 3)
    (cover : ∀ v ∈ tsupport φ, ∀ w ∈ tsupport φ,
      ∃ t ∈ Icc a b, X t - Y t = s*v-r*w) :
    (1:ℝ)/3 ≤ ∫ t in a..b, ∫ x : ℝ, leafShape φ r (x-X t) * leafShape φ s (x-Y t) := by
  have h : MonotoneOn (fun t => Y t - X t) (Icc a b) := by
    intro x hx' y hy' hxy
    have hh : X y - Y y ≤ X x - Y x := hm hx' hy' hxy
    linarith
  have h' := crossing hφ hH hs hr hy hx h hv (fun v hv' w hw' => by
    obtain ⟨t,ht,e⟩ := cover w hw' v hv'
    exact ⟨t,ht,by linarith⟩)
  simp_rw [mul_comm (leafShape φ r _)]
  exact h'


-- TeX 670–674, 704. Use only the completed support crossing by time t.
-- The bath of other interactions is retained in StationaryBalance.
open Real Glass.Reverse12
theorem amount_after_crossing {γ h A K H ω z y t x : ℝ} {ma md B m R : ℝ → ℝ}
    (e : Assigned γ h A K H ω z y φ X Y ma md B)
    (hg : 1 < γ) (hh : 0 < h) (ha : 0 < A)
    (hH : 2048 ≤ H) (hz : z ∈ Icc (-1) 3) (hy : y ∈ Icc (-1/8) (9/8))
    (hw : 0 < ω) (hw' : ω ≤ 1/4) (hφ : IsLeafKernel φ)
    (hm : StationaryBalance K H m R B) (ht : t ∈ Icc 0 H) (hx : |x-y| ≤ ω)
    (cover : ∀ v ∈ tsupport φ, ∀ w ∈ tsupport φ,
      ∃ u ∈ Icc 0 t, X u - Y u = ω^5*v-ω^5*w) :
    amountCoeff γ h A K * (md 0)^3 * ma 0 / ω ≤ m t * leafShape φ (2*ω) (x-y) := by
  obtain ⟨τ,hc⟩ := e.crossing hH hz hy hw hw' hφ
  have hseg : uIcc 0 t ⊆ uIcc 0 H := by
    rw [uIcc_of_le ht.1,uIcc_of_le (ht.1.trans ht.2)]; exact Icc_subset_Icc_right ht.2
  have hsub : Icc 0 t ⊆ Icc 0 H := Icc_subset_Icc_right ht.2
  have hr : 0 < ω^5 := by positivity
  have hl := crossing hφ ht.1 hr hr (hc.xac.mono hseg) (hc.yac.mono hseg)
    (fun _ hx _ hy h => sub_le_sub (hc.xdir (hsub hx) (hsub hy) h) (hc.ydir (hsub hx) (hsub hy) h))
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hc.speed) cover
  obtain ⟨hi,_⟩ := designated_crossing hφ (ht.1.trans ht.2) hr hr hc.xac hc.yac hc.speed
    hc.start hc.finish
  have hi' := hi.mono_set hseg
  have hu := e.target.start
  have hv := e.principal.start
  have he := exp_pos (-K)
  have hp := birthCoeff_pos hg hh ha he
  have hmt := hm.passed ht
  have hb : birthCoeff γ h A (exp (-K)) * (md 0)^3 * ma 0 * (1/3) ≤ ∫ u in (0:ℝ)..t, B u := by
    apply (mul_le_mul_of_nonneg_left hl (by positivity :
      0 ≤ birthCoeff γ h A (exp (-K)) * (md 0)^3 * ma 0)).trans
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_ae_restrict ht.1 (hi'.const_mul _) hmt.births
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hc.source,
      ae_restrict_mem measurableSet_Icc] with u hu' htime
    obtain ⟨h₁,h₂,h₃,F,hF,hB,hrow⟩ := hu'
    apply le_trans _ hB
    apply designated_space (X := X u) (Y := Y u) hg ha he hu hv h₁ h₂ h₃ hφ hr hr hF
    filter_upwards [hrow] with v hv'
    exact ⟨hv'.1,fun hn => hv'.2 ((designated_location hφ hr hr hc.xdir hc.ydir hc.time
      hc.xpos hc.ypos (hsub htime) hn).trans_le hc.radius) hn⟩
  have hmass := (birth_factor ht.1 hmt.mass hmt.start hmt.rate hmt.births hmt.sign hmt.ode hmt.bound).1
  have h₁ := (mul_le_mul_of_nonneg_left (hb.trans (le_add_of_nonneg_left hmt.start))
    he.le).trans hmass
  refine le_trans ?_ (mul_le_mul h₁ (leafShape_stationary hφ hw hx) (by positivity)
    (le_trans (by positivity) h₁))
  exact le_of_eq (by unfold amountCoeff; ring)

end Recheck21
