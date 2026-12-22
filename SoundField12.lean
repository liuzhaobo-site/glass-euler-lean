import MeanFive12
import Borel12
import Launch12
open Real Set Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace Glass.TrainMesh12
open New12 Walk12 Walk12.Chain Launch12 Average12
variable {γ b r B v u : ℝ} {n : ℕ} {X : ℝ → ℝ} {U W : Path}

def profileField (γ : ℝ) (U : Path) (t y : ℝ) : ℝ :=
  if y+3 ∈ Ioo (0:ℝ) 6 then speedAt γ (U t (y+3)) else 0

theorem profile_measurable (hf : Measurable (Function.uncurry U)) :
    Measurable (Function.uncurry (profileField γ U)) := by
  have hg : Measurable (fun z : ℝ × ℝ => z.2+3) := measurable_snd.add_const _
  exact Measurable.ite (hg measurableSet_Ioo)
    ((speed_measurable γ).comp (hf.comp (measurable_fst.prodMk hg))) measurable_const

theorem shifted_ae {P : ℝ → Prop} (h : ∀ᵐ y ∂dx 6, P y) :
    ∀ᵐ y, y+3 ∈ Ioo (0:ℝ) 6 → P (y+3) :=
  (measurePreserving_add_right volume (3:ℝ)).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Ioo).mp h)

theorem profile_strip (ht : ∀ t ∈ Icc (0:ℝ) 2, SliceEq 6 (U t) (W t))
    (hs : ∀ t ∈ Icc (0:ℝ) 2, Clear γ b u v (X t+3) (W t))
    (hm : MainMotion γ b r X) (hz : X 0 = 0)
    (hw : width n b ≤ 1/8) (hv : 4*v+b^2 ≤ b/32) :
    ∀ t ∈ Icc (0:ℝ) (4/3), ∀ᵐ y, X t-y ∈ Ioo 0 (1/4+width n b) →
      |profileField γ U t y - chi γ (2*b)| ≤ b/32 := by
  intro t ht'
  have h : t ∈ Icc (0:ℝ) 2 := ⟨ht'.1,ht'.2.trans (by norm_num)⟩
  have hX := hm.coarse 0 ⟨le_rfl,by norm_num⟩ t h h.1
  rw [hz] at hX
  filter_upwards [shifted_ae (ht t h),shifted_ae (hs t h)] with y hy hy' hxy
  have hmem : y+3 ∈ Ioo (0:ℝ) 6 :=
    ⟨by linarith only [hX.1,hxy.2,hw,h.1],by linarith only [hX.2,hxy.1,h.2]⟩
  rw [profileField,ite_eq_left hmem,hy hmem]
  exact (((hy' hmem).2 (by linarith only [hxy.1])
    (by linarith only [hxy.2,hw])).2.2.1).trans hv

theorem field_deriv {T ν : ℝ} {Y : ℝ → ℝ} (ht : T ∈ Icc (0:ℝ) (4/3))
    (hν : 0 < ν) (he : ∀ t ∈ Icc (0:ℝ) 2, SliceEq 6 (U t) (W t))
    (hf : MarkerFlow (4/3) (fun t => mean ν (profileField γ U t)) Y)
    (hY : ∀ t ∈ Icc 0 T, 0 ≤ Y t+3-ν ∧ Y t+3 < 6) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), deriv (fun u => Y u+3) t =
      (∫ z in (Y t+3-ν)..(Y t+3), speedAt γ (W t z))/ν := by
  have h0 : (0:ℝ) ∈ Icc 0 (4/3:ℝ) := ⟨le_rfl,by norm_num⟩
  have hi := (hf _ h0 _ ht ht.1).1
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Ioo] with t hd hh
  have hu := Ioo_subset_Icc_self hh
  rw [uIcc_of_le ht.1] at hd
  have hx : HasDerivAt (fun u => Y u+3) (mean ν (profileField γ U t) (Y t)) t := by
    apply ((hd hu 0 (left_mem_Icc.mpr ht.1)).const_add (Y 0+3)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hh.1 hh.2] with s hs
    rw [← (hf 0 h0 s ⟨hs.1.le,hs.2.le.trans ht.2⟩ hs.1.le).2]
    ring
  rw [hx.deriv,mean,show Y t+3-ν = Y t-ν+3 by ring,
    ← intervalIntegral.integral_comp_add_right (fun z => speedAt γ (W t z)) 3]
  congr 1
  rw [intervalIntegral.integral_of_le (sub_le_self _ hν.le),
    intervalIntegral.integral_of_le (sub_le_self _ hν.le)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (shifted_ae (he t ⟨hu.1,hu.2.trans (ht.2.trans (by norm_num))⟩))]
    with z hz heq
  have hm : z+3 ∈ Ioo (0:ℝ) 6 :=
    ⟨by linarith only [(hY t hu).1,hz.1],by linarith only [(hY t hu).2,hz.2]⟩
  simp only [profileField,ite_eq_left hm,heq hm]

end Glass.TrainMesh12

namespace Glass.TrainMesh12
open New12 Walk12 Walk12.Chain Launch12 Average12
variable {γ b r B v u : ℝ} {n : ℕ} {X : ℝ → ℝ} {U W : Path} {R : Set State} {t : ℝ}

theorem profile_bound (hB : 0 ≤ B)
    (hb : ∀ z ∈ R, ‖speedAt γ z‖ ≤ B)
    (h : ∀ᵐ y ∂dx 6, U t y ∈ R) :
    ∀ᵐ y, |profileField γ U t y| ≤ B := by
  filter_upwards [shifted_ae h] with y hy
  unfold profileField
  split
  next h => exact (Real.norm_eq_abs _).symm.trans_le (hb _ (hy h))
  simpa using hB

theorem profile_distance {A : ℝ≥0} (ha : LipschitzOnWith A (speedAt γ) R)
    (hf : Integrable (U t) (dx 6)) (hg : Integrable (W t) (dx 6))
    (hf' : ∀ᵐ y ∂dx 6, U t y ∈ R) (hg' : ∀ᵐ y ∂dx 6, W t y ∈ R) :
    (∫ y, |profileField γ U t y - profileField γ W t y|) ≤ A*l1 6 (U t) (W t) := by
  let f (z : ℝ) := |speedAt γ (U t z) - speedAt γ (W t z)|
  have he (y : ℝ) : |profileField γ U t y - profileField γ W t y| =
      (Ioo (0:ℝ) 6).indicator f (y+3) := by
    by_cases hy : y+3 ∈ Ioo (0:ℝ) 6 <;> simp [profileField,hy,f]
  simp_rw [he]
  rw [integral_add_right_eq_self,integral_indicator measurableSet_Ioo,l1,← integral_const_mul]
  have hm : Measurable (speedAt γ) := speed_measurable _
  have hm' : AEStronglyMeasurable f (dx 6) :=
    (continuous_abs.measurable.comp_aemeasurable ((hm.comp_aemeasurable hf.aemeasurable).sub
      (hm.comp_aemeasurable hg.aemeasurable))).aestronglyMeasurable
  have h := (hf.sub hg).norm.const_mul (A:ℝ)
  have hs : ∀ᵐ z ∂dx 6, f z ≤ A*‖U t z-W t z‖ := by
    filter_upwards [hf',hg'] with z hz hw
    exact (Real.norm_eq_abs _).symm.trans_le (ha.norm_sub_le hz hw)
  exact integral_mono_ae (h.mono' hm' (hs.mono fun z hz => by
    simpa [f] using hz)) h hs





variable {A : Type*} [TopologicalSpace A] {G : A → Path}
  {Z : A → ℝ → ℝ → ℝ}

omit [TopologicalSpace A] in
theorem compact_discrepancy (hm : ∀ a, Measurable (Function.uncurry (Z a)))
    (hb : ∀ a t, t ∈ Icc (0:ℝ) (4/3) → ∀ᵐ y, |Z a t y| ≤ B)
    (hs : ∀ a t y, y ∉ Ioo (-3:ℝ) 3 → Z a t y = 0) (a z : A) :
    Integrable (discrepancy Z a z) (spacetime (4/3)) := by
  let d := discrepancy Z a z
  let w := (Ioo (-3:ℝ) 3).indicator (fun _ => 2*B)
  have hw : Integrable w := (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by simp))
  have hw' : Integrable (fun p : ℝ × ℝ => w p.2) (spacetime (4/3)) := by
    have : IsFiniteMeasure (volume.restrict (Icc (0:ℝ) (4/3))) := by infer_instance
    exact hw.comp_snd _
  have hd : Measurable d := continuous_abs.measurable.comp ((hm a).sub (hm z))
  refine hw'.mono' hd.aestronglyMeasurable ?_
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hd.norm
    ((measurable_const.indicator measurableSet_Ioo).comp measurable_snd))).mpr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  filter_upwards [hb a t ht,hb z t ht] with y hy hy'
  change ‖|Z a t y-Z z t y|‖ ≤ w y
  rw [Real.norm_eq_abs,abs_abs]
  by_cases h : y ∈ Ioo (-3:ℝ) 3
  · rw [show w y = 2*B from indicator_of_mem h _,two_mul]
    exact (abs_sub _ _).trans (add_le_add hy hy')
  simp [w,h,hs a t y h,hs z t y h]



theorem profile_continuous {J : ℝ≥0} (ha : LipschitzOnWith J (speedAt γ) R)
    (hi : ∀ a t, t ∈ Icc (0:ℝ) (4/3) → Integrable (G a t) (dx 6))
    (hr : ∀ a t, t ∈ Icc (0:ℝ) (4/3) → ∀ᵐ y ∂dx 6, G a t y ∈ R)
    (hd : ∀ a z, Integrable (discrepancy (fun a => profileField γ (G a)) a z) (spacetime (4/3)))
    (hc : ∀ a (δ : ℝ), 0 < δ → ∀ᶠ z in 𝓝 a, ∀ t ∈ Icc (0:ℝ) (4/3),
      l1 6 (G a t) (G z t) ≤ δ) (a : A) :
    Tendsto (fun z => ∫ p, discrepancy (fun a => profileField γ (G a)) a z p
      ∂spacetime (4/3)) (𝓝 a) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(2*(J+1))
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hc a δ hδ] with z hz
  have hn : 0 ≤ ∫ p, discrepancy (fun a => profileField γ (G a)) a z p ∂spacetime (4/3) := integral_nonneg fun _ => abs_nonneg _ 
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn,
    integral_prod _ (hd a z)]
  have hle := (hd a z).integral_prod_left
  have h : (∫ t in Icc (0:ℝ) (4/3), ∫ y, discrepancy
      (fun a => profileField γ (G a)) a z (t,y)) ≤
      ∫ _ in Icc (0:ℝ) (4/3), (J:ℝ)*δ := by
    apply integral_mono_ae hle (integrableOn_const (by simp))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (profile_distance ha (hi a t ht) (hi z t ht) (hr a t ht) (hr z t ht)).trans
      (mul_le_mul_of_nonneg_left (hz t ht) J.coe_nonneg)
  refine h.trans_lt ?_
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by norm_num),smul_eq_mul]
  have eq : δ*(2*(J+1)) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [eq,hδ,hε]

end Glass.TrainMesh12



namespace Glass.TrainMesh12
open New12 Walk12 Walk12.Chain Launch12 Average12
variable {A : Type*} [TopologicalSpace A] {γ b r B v u : ℝ}
  {X : A → ℝ → ℝ} {G : A → Path} {R : Set State}

theorem continuous_path (hg : 1 < γ) (hR : IsCompact R) (hp : R ⊆ {z | Physical γ z})
    (hi : ∀ a t, t ∈ Icc (0:ℝ) 2 → Integrable (G a t) (dx 6))
    (hr : ∀ a t, t ∈ Icc (0:ℝ) 2 → ∀ᵐ y ∂dx 6, G a t y ∈ R)
    (hs : ∀ a t, t ∈ Icc (0:ℝ) 2 → Clear γ b u v (X a t+3) (G a t))
    (hm : ∀ a, MainMotion γ b r (X a)) (hz : ∀ a, X a 0 = 0)
    (hgap : 2*max u v < b)
    (hc : ∀ a (δ : ℝ), 0 < δ → ∀ᶠ z in 𝓝 a, ∀ t ∈ Icc (0:ℝ) 2,
      l1 6 (G a t) (G z t) ≤ δ) :
    Continuous (fun a t => X a (min 2 (max 0 t))) := by
  have hq : ContDiffOn ℝ 1 (fun z => log (pressure γ z)) {z | Physical γ z} :=
    ((pressure_smooth γ).log (fun _ h => h.2.ne')).of_le (by decide)
  obtain ⟨J,hJ⟩ := ((hq.locallyLipschitzOn (physical_convex hg)).mono hp).exists_lipschitzOnWith_of_compact hR
  obtain ⟨q,hL,he⟩ := hJ.extend_real
  have hv (a : A) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 2) :
      Visible q 6 (3/8) b (max u v) (X a t+3) (G a t) := by
    have hm' := (hm a).coarse 0 ⟨le_rfl,by norm_num⟩ t ht ht.1
    rw [hz] at hm'
    refine ⟨⟨by linarith only [hm'.1,ht.1],by linarith only [hm'.2,ht.2]⟩,hi a t ht,?_⟩
    filter_upwards [hr a t ht,hs a t ht] with y hy hh
    rw [← he hy]
    exact ⟨fun e => ((hh.1 e).1.trans (le_max_left _ _)),
      fun e e' => (hh.2 e e').1.trans (le_max_right _ _)⟩
  apply continuous_pi
  intro t
  let s := min 2 (max (0:ℝ) t)
  have ht : s ∈ Icc (0:ℝ) 2 :=
    ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hpos := sub_pos.mpr hgap
  let δ := min (3/8) ε * (b-2*max u v) / (J+1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [hc a δ hd] with z hz'
  have h := (visible_distance hL (by norm_num) (hv a s ht) (hv z s ht)).trans
    (mul_le_mul_of_nonneg_left (hz' s ht) J.coe_nonneg)
  rw [add_sub_add_right_eq_sub] at h
  have eq : δ*(J+1) = min (3/8) ε * (b-2*max u v) := div_mul_cancel₀ _ (by positivity)
  change dist (X z s) (X a s) < ε
  rw [dist_comm,Real.dist_eq]
  by_contra! e
  have hx := mul_le_mul_of_nonneg_right (min_le_min_left (3/8:ℝ) e) hpos.le
  linarith only [h,hx,eq,hd]
end Glass.TrainMesh12



namespace Glass.TrainMesh12
open New12 Walk12 Walk12.Chain Launch12 Average12
variable {A : Type*} [TopologicalSpace A] {γ b r v u : ℝ} {n : ℕ}
  {X : A → ℝ → ℝ} {G : A → Path} {R : Set State}

def freeze (Y : ℝ → ℝ) (t : ℝ) := Y (min 2 (max 0 t))

theorem freeze_eq {t : ℝ} (Y : ℝ → ℝ) (ht : t ∈ Icc (0:ℝ) (4/3)) :
    freeze Y t = Y t := by
  rw [freeze,max_eq_right ht.1,min_eq_right (ht.2.trans (by norm_num))]

theorem launch_data (hg : 1 < γ) (hR : IsCompact R) (hp : R ⊆ {z | Physical γ z})
    (hi : ∀ a, TimeContinuous 6 8 (G a))
    (hr : ∀ a t, t ∈ Icc (0:ℝ) 2 → ∀ᵐ y ∂dx 6, G a t y ∈ R)
    (hs : ∀ a t, t ∈ Icc (0:ℝ) 2 → Clear γ b u v (X a t+3) (G a t))
    (hm : ∀ a, MainMotion γ b r (X a)) (hz : ∀ a, X a 0 = 0)
    (hgap : 2*max u v < b) (hb : 7*r ≤ b/32)
    (hw : width n b ≤ 1/8) (hv : 4*v+b^2 ≤ b/32)
    (hc : ∀ a (δ : ℝ), 0 < δ → ∀ᶠ z in 𝓝 a, ∀ t ∈ Icc (0:ℝ) 2,
      l1 6 (G a t) (G z t) ≤ δ) :
    ∃ (B : ℝ) (U : A → Path), (∀ a t, t ∈ Icc (0:ℝ) 2 → SliceEq 6 (U a t) (G a t)) ∧
      Launch12.Data γ b B (edges n) (fun a => freeze (X a)) (fun a => profileField γ (U a)) := by
  choose U hU he using fun a => borel_rep (by norm_num : (0:ℝ) < 6) (hi a)
  have h2 : Icc (0:ℝ) 2 ⊆ Icc (0:ℝ) 8 := Icc_subset_Icc_right (by norm_num)
  have h4 : Icc (0:ℝ) (4/3) ⊆ Icc (0:ℝ) 2 := Icc_subset_Icc_right (by norm_num)
  obtain ⟨J,hJ⟩ := speed_lip hg hR hp
  obtain ⟨B,hB⟩ := hR.exists_bound_of_continuousOn hJ.continuousOn
  have hmem (a) (t : ℝ) (ht : t ∈ Icc (0:ℝ) (4/3)) : ∀ᵐ y ∂dx 6, U a t y ∈ R := by
    filter_upwards [he a t (h2 (h4 ht)),hr a t (h4 ht)] with y hy hy'
    rw [hy]; exact hy'
  have hmeas (a) := profile_measurable (γ := γ) (hU a)
  have hbd (a t) (ht : t ∈ Icc (0:ℝ) (4/3)) :=
    profile_bound (le_max_left 0 B) (fun z h => (hB z h).trans (le_max_right 0 B)) (hmem a t ht)
  have hd := compact_discrepancy hmeas hbd (by
    intro a t y hy
    rw [profileField,ite_eq_right]
    exact fun h => hy ⟨by linarith only [h.1],by linarith only [h.2]⟩)
  refine ⟨max 0 B,U,fun a t ht => he a t (h2 ht),?_,?_,?_,(edges_valid n).1,
    (edges_valid n).2,hmeas,hbd,hd,?_,?_⟩
  · intro a s h₁ t h₂ hst
    rw [freeze_eq _ h₁,freeze_eq _ h₂]
    have h := (hm a).band s (h4 h₁) t (h4 h₂) hst
    constructor <;> linarith only [h.1,h.2,mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hst)]
  · intro a
    simp [freeze,hz]
  · exact continuous_path hg hR hp (fun a t ht => (hi a t (h2 ht)).1) hr hs hm hz hgap hc
  · intro a
    refine profile_continuous hJ (fun a t ht => (hi a t (h2 (h4 ht))).1.congr (he a t (h2 (h4 ht))).symm) hmem hd ?_ a
    intro a δ hδ
    filter_upwards [hc a δ hδ] with z hz'
    intro t ht
    rw [l1_of_eq (he a t (h2 (h4 ht))) (he z t (h2 (h4 ht)))]
    exact hz' t (h4 ht)
  · intro a t ht
    rw [freeze_eq _ ht]
    exact profile_strip (fun t ht => he a t (h2 ht)) (hs a) (hm a) (hz a) hw hv t ht
end Glass.TrainMesh12
