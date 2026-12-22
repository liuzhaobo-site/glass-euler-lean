import Paper.Sections.TraceIdentity
import Paper.Sections.Entropy

/-! Dual upper bound for entropy production via a time-independent
spatial mask and the endpoint trace inequality. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace Glass.EntropyLocal12

private theorem plateau {a b : ℝ} {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ioo a b) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo a b ∧
      (∀ x, ψ x ∈ Icc (0:ℝ) 1) ∧ (∀ x ∈ K, ψ x = 1) := by
  obtain ⟨V,ho,hv,hc⟩ := normal_exists_closure_subset hK.isClosed isOpen_Ioo hsub
  obtain ⟨ψ,hd,hr,hs,he⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) ho hK.isClosed hv
  have ht : tsupport ψ ⊆ Ioo a b := by rwa [tsupport,hs]
  exact ⟨ψ,hd,isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (ht.trans Ioo_subset_Icc_self),ht,fun x => hr (mem_range_self x),fun x => (he x).mp⟩

private theorem mask {L T : ℝ} {φ : Test} (hT₀ : 0 ≤ T) (hp : IsTest L T φ)
    (hb : ∀ z, |φ z| ≤ 1) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ x, ψ x ∈ Icc (0:ℝ) 1) ∧
    ∃ F : Test, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ univ ×ˢ Ioo 0 L ∧
      (∀ z, 0 ≤ F z) ∧ (∀ x, F (0,x) = ψ x) ∧ (∀ x, F (T,x) = ψ x) ∧
      ∀ z ∈ strip L T, fderiv ℝ F z (1,0) = -fderiv ℝ φ z (1,0) := by
  obtain ⟨θ,ht,htc,_,htb,hte⟩ := plateau (a := -1) (b := T+1)
    (isCompact_Icc (a := 0) (b := T)) (by
      intro x hx; exact ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  obtain ⟨ψ,hψ,hψc,hψs,hψb,hψe⟩ := plateau (a := 0) (b := L)
    (hp.2.1.image continuous_snd) (by
      rintro _ ⟨z,hz,rfl⟩; exact (hp.2.2 hz).2)
  let G : Test := fun z => θ z.1 * ψ z.2
  have hg : ContDiff ℝ ∞ G := (ht.comp contDiff_fst).mul (hψ.comp contDiff_snd)
  have hone (z : ℝ × ℝ) (hz : z ∈ tsupport φ) : G z = 1 := by
    unfold G
    rw [hte _ (Ioo_subset_Icc_self (hp.2.2 hz).1),
      hψe _ (mem_image_of_mem Prod.snd hz),one_mul]
  have hs : tsupport (G-φ) ⊆ tsupport θ ×ˢ tsupport ψ := by
    apply closure_minimal _ ((isClosed_tsupport θ).prod (isClosed_tsupport ψ))
    intro z hz
    have h : G z ≠ 0 := by
      intro h₀
      by_cases h₁ : z ∈ tsupport φ
      · exact one_ne_zero ((hone z h₁).symm.trans h₀)
      exact hz (by rw [Pi.sub_apply,h₀,image_eq_zero_of_notMem_tsupport h₁,sub_zero])
    exact ⟨subset_closure (show θ z.1 ≠ 0 from left_ne_zero_of_mul h),
      subset_closure (show ψ z.2 ≠ 0 from right_ne_zero_of_mul h)⟩
  refine ⟨ψ,hψ.continuous,hψb,G-φ,hg.sub hp.1,
    (htc.prod hψc).of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (Set.prod_mono (subset_univ _) hψs),?_,?_,?_,?_⟩
  · intro z
    rw [Pi.sub_apply,sub_nonneg]
    by_cases hz : z ∈ tsupport φ
    · exact (le_abs_self _).trans ((hb z).trans_eq (hone z hz).symm)
    rw [image_eq_zero_of_notMem_tsupport hz]
    exact mul_nonneg (htb _).1 (hψb _).1
  · intro x
    have hx : (0,x) ∉ tsupport φ := fun h => lt_irrefl _ (hp.2.2 h).1.1
    simp [G,hte 0 (left_mem_Icc.mpr hT₀),image_eq_zero_of_notMem_tsupport hx]
  · intro x
    have hx : (T,x) ∉ tsupport φ := fun h => lt_irrefl _ (hp.2.2 h).1.2
    simp [G,hte T (right_mem_Icc.mpr hT₀),image_eq_zero_of_notMem_tsupport hx]
  intro z hz
  have ht' : θ =ᶠ[𝓝 z.1] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhds hz.1.1 hz.1.2] with y hy
    exact hte _ (Ioo_subset_Icc_self hy)
  have h₁ := (ht.differentiable (by simp) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have h₂ := (hψ.differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd
  have hzero : fderiv ℝ G z (1,0) = 0 := by
    change fderiv ℝ ((θ ∘ Prod.fst) * (ψ ∘ Prod.snd)) z (1,0) = _
    rw [(h₁.mul h₂).fderiv]
    simp [ht'.deriv_eq]
  rw [fderiv_sub (hg.differentiable (by simp) z) (hp.1.differentiable (by simp) z)]
  simp [hzero]

theorem entropy_derivative_bound {γ L T : ℝ} {U : Path}
    (hg : 1 < γ) (_hL : 0 < L) (hT : 0 < T)
    (hu : Admissible γ L T U) (hc : TimeContinuous L T U)
    {φ : Test} (hp : IsTest L T φ) (hb : ∀ z, |φ z| ≤ 1) :
    -(∫ z in strip L T, entropy γ (U z.1 z.2) * fderiv ℝ φ z (1,0)) ≤
      ∫ x, entropy γ (U T x)-entropy γ (U 0 x) ∂dx L := by
  obtain ⟨ψ,hψ,hbψ,F,hf,hfc,hfs,hn,h₀,h₁,hd⟩ := mask hT.le hp hb
  have he := (trace_entropy hg hT hu hc (neg_entropy_pair hg) hf hfc hfs hn).2
  have hw : weak L T U (fun u => -entropy γ u) (fun _ => 0) F =
      ∫ z in strip L T, entropy γ (U z.1 z.2) * fderiv ℝ φ z (1,0) := by
    apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
    intro z hz
    simp only [hd z hz,neg_mul_neg,zero_mul,add_zero]
  have hT₀ := left_mem_Icc.mpr hT.le
  have hT₁ := right_mem_Icc.mpr hT.le
  have hI (t : ℝ) (ht : t ∈ Icc 0 T) := entropy_integrable hg hu hc ht
  have hwψ : ∀ᵐ x ∂dx L, ‖ψ x‖ ≤ 1 := Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (hbψ x).1]
    exact (hbψ x).2
  have hIψ (t : ℝ) (ht : t ∈ Icc 0 T) := (hI t ht).mul_bdd hψ.aestronglyMeasurable hwψ
  rw [hw] at he
  simp only [sectionValue,h₀,h₁,neg_mul,integral_neg] at he
  have hle : (∫ x, entropy γ (U T x)*ψ x ∂dx L) -
      (∫ x, entropy γ (U 0 x)*ψ x ∂dx L) ≤
      ∫ x, entropy γ (U T x)-entropy γ (U 0 x) ∂dx L := by
    rw [← integral_sub (hIψ T hT₁) (hIψ 0 hT₀)]
    refine integral_mono_ae ((hIψ T hT₁).sub (hIψ 0 hT₀)) ((hI T hT₁).sub (hI 0 hT₀)) ?_
    filter_upwards [entropy_monotone hg hT hu hc hT₀ hT₁ hT.le] with x hx
    change entropy γ (U T x)*ψ x - entropy γ (U 0 x)*ψ x ≤ _
    rw [← sub_mul]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hx) (hbψ x).2
  exact le_trans (by linarith only [he]) hle

end Glass.EntropyLocal12
