import JumpDefect12
import Transverse12
import Paper.Sections.StripParts
import Paper.Sections.JoinTest
import Paper.Sections.CutWeak

/-! A graph trace is identified by integrals on open layers. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
namespace Glass.Green12
variable {a d R T : ℝ} {U V : Path} {E Q : State → ℝ} {φ F : Test}

def line (a d x : ℝ) := a + d * (1-x)
def gap (a d : ℝ) (z : ℝ × ℝ) := z.1 - line a d z.2
def width (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
def ramp (n : ℕ) (t : ℝ) := smoothTransition ((t - width n) / width n)
def weight (a d : ℝ) (n : ℕ) (z : ℝ × ℝ) := deriv (ramp n) (gap a d z)
def side (s : Bool) (u : ℝ) := if s then u else 1-u
def cut (a d : ℝ) (s : Bool) (n : ℕ) (φ : Test) : Test :=
  fun z => side s (ramp n (gap a d z)) * φ z
def piece (a d : ℝ) (s : Bool) (F : Test) : Test :=
  fun z => F z * side s (if 0 < gap a d z then 1 else 0)
def face (d : ℝ) (U : Path) (E Q : State → ℝ) (φ : Test) : Test :=
  fun z => (E (U z.1 z.2) + d * Q (U z.1 z.2)) * φ z
def boundary (a d : ℝ) (f : Profile) (E Q : State → ℝ) (φ : Test) (x : ℝ) :=
  (E (f x) + d * Q (f x)) * φ (line a d x,x)

def Layer (a d T : ℝ) (F : Test) (g : ℝ → ℝ) : Prop :=
  Tendsto (fun n => ∫ z in strip 1 T, F z * weight a d n z)
    atTop (𝓝 (∫ x, g x ∂dx 1))

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity
theorem narrow : Tendsto (fun n => 2 * width n) atTop (𝓝 0) := by
  simpa only [width,mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2

theorem ramp_smooth (n : ℕ) : ContDiff ℝ ∞ (ramp n) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
theorem ramp_left {n : ℕ} {t : ℝ} (h : t ≤ width n) : ramp n t = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) (width_pos n).le)
theorem ramp_right {n : ℕ} {t : ℝ} (h : 2*width n ≤ t) : ramp n t = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (width_pos n)).mpr (by linarith))
theorem ramp_mono (n : ℕ) : Monotone (ramp n) := fun _ _ h =>
  smoothTransition.monotone (div_le_div_of_nonneg_right
    (sub_le_sub_right h _) (width_pos n).le)
theorem gap_smooth (a d : ℝ) : ContDiff ℝ ∞ (gap a d) := by
  unfold gap line; fun_prop
theorem weight_cont (a d : ℝ) (n : ℕ) : Continuous (weight a d n) :=
  ((ramp_smooth n).continuous_deriv (by simp)).comp (gap_smooth _ _).continuous

theorem weight_nonneg (a d : ℝ) (n : ℕ) (z : ℝ × ℝ) :
    0 ≤ weight a d n z := (ramp_mono n).deriv_nonneg

theorem weight_support {n : ℕ} {z : ℝ × ℝ} (h : weight a d n z ≠ 0) :
    gap a d z ∈ Icc (width n) (2*width n) := by
  unfold weight at h
  constructor <;> by_contra! he
  · have hc : ramp n =ᶠ[𝓝 (gap a d z)] (fun _ => 0) := by
      filter_upwards [gt_mem_nhds he] with t ht using ramp_left ht.le
    exact h (by rw [hc.deriv_eq,deriv_const'])
  · have hc : ramp n =ᶠ[𝓝 (gap a d z)] (fun _ => 1) := by
      filter_upwards [lt_mem_nhds he] with t ht using ramp_right ht.le
    exact h (by rw [hc.deriv_eq,deriv_const'])


theorem weight_mass {n : ℕ} {x : ℝ} (h : 0 ≤ line a d x) (h' : line a d x + 2*width n ≤ T) :
    (∫ t, weight a d n (t,x) ∂dx T) = 1 := by
  let f := fun t => ramp n (t-line a d x)
  have hf : ContDiff ℝ ∞ f := (ramp_smooth n).comp (contDiff_id.sub contDiff_const)
  have he : (fun t => weight a d n (t,x)) = deriv f := by
    funext t
    have hd := ((ramp_smooth n).differentiable (by simp) (t-line a d x)).hasDerivAt.comp t
      ((hasDerivAt_id' t).sub_const (line a d x))
    simpa only [f,weight,gap,Function.comp_def,mul_one] using hd.deriv.symm
  have hp := width_pos n
  rw [he,dx,← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : 0 ≤ T),
    intervalIntegral.integral_deriv_eq_sub' _ rfl
      (fun t _ => hf.differentiable (by simp) t) (hf.continuous_deriv (by simp)).continuousOn]
  exact (congrArg₂ (· - ·) (show f T = 1 from ramp_right (by linarith))
    (show f 0 = 0 from ramp_left (by linarith))).trans (sub_zero _)

theorem cut_smooth (hφ : ContDiff ℝ ∞ φ) (a d : ℝ) (s : Bool) (n : ℕ) :
    ContDiff ℝ ∞ (cut a d s n φ) := by
  have h := (ramp_smooth n).comp (gap_smooth a d)
  cases s
  · exact (contDiff_const.sub h).mul hφ
  · exact h.mul hφ

theorem cut_support (a d : ℝ) (s : Bool) (n : ℕ) (φ : Test) :
    tsupport (cut a d s n φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport φ)
  intro z hz
  exact subset_closure (right_ne_zero_of_mul (show side s (ramp n (gap a d z)) * φ z ≠ 0 from hz))

theorem front_cut {n : ℕ} (hφ : IsTest 1 T φ)
    (hr : ∀ x ∈ Ioo (0:ℝ) 1, line a d x + 2*width n < R) :
    IsTest 1 R (cut a d false n φ) := by
  have hs := cut_support a d false n φ
  have ht : tsupport (cut a d false n φ) ⊆ {z | gap a d z ≤ 2*width n} := by
    apply closure_minimal _ (isClosed_le (gap_smooth a d).continuous continuous_const)
    intro z hz
    change gap a d z ≤ _
    by_contra! h
    exact hz (by simp [cut,side,ramp_right h.le])
  refine ⟨cut_smooth hφ.1 _ _ _ _,hφ.2.1.of_isClosed_subset (isClosed_tsupport _) hs,?_⟩
  intro z hz
  have hp := hφ.2.2 (hs hz)
  have hh : z.1-line a d z.2 ≤ 2*width n := ht hz
  exact ⟨⟨hp.1.1,by linarith [hr z.2 hp.2]⟩,hp.2⟩

theorem back_cut (hφ : IsTest 1 T φ) (a d : ℝ) (n : ℕ) :
    IsTest 1 T (cut a d true n φ) ∧ tsupport (cut a d true n φ) ⊆ {z | 0 < gap a d z} := by
  have hs := cut_support a d true n φ
  refine ⟨⟨cut_smooth hφ.1 _ _ _ _,hφ.2.1.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans hφ.2.2⟩,?_⟩
  refine Subset.trans (b := {z | width n ≤ gap a d z}) ?_
    (fun z hz => (width_pos n).trans_le hz)
  apply closure_minimal _ (isClosed_le continuous_const (gap_smooth a d).continuous)
  intro z hz
  change width n ≤ _
  by_contra! h
  exact hz (by simp [cut,side,ramp_left h.le])


theorem side_bdd (s : Bool) (n : ℕ) (t : ℝ) : side s (ramp n t) ∈ Icc (0:ℝ) 1 := by
  have h : 0 ≤ ramp n t := smoothTransition.nonneg _
  have h' : ramp n t ≤ 1 := smoothTransition.le_one _
  cases s
  · exact ⟨sub_nonneg.mpr h',sub_le_self _ h⟩
  · exact ⟨h,h'⟩

theorem cut_expansion (hφ : ContDiff ℝ ∞ φ) (U : Path) (E Q : State → ℝ)
    (a d : ℝ) (s : Bool) (n : ℕ) (z : ℝ × ℝ) :
    weakFn U E Q (cut a d s n φ) z =
      weakFn U E Q φ z * side s (ramp n (gap a d z)) +
        (face d U E Q φ z * weight a d n z) * (if s then 1 else -1) := by
  have h₁ : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have h₂ : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have ht := h₁.sub ((hasFDerivAt_const a z).add
      (((hasFDerivAt_const (1:ℝ) z).sub h₂).const_mul d))
  have hp := (hφ.differentiable (by simp) z).hasFDerivAt
  have hd := ((ramp_smooth n).differentiable (by simp) (gap a d z)).hasFDerivAt.comp z ht
  unfold weakFn weight face
  cases s
  · have he := (((hasFDerivAt_const (1:ℝ) z).sub hd).mul hp).fderiv
    change fderiv ℝ (cut a d false n φ) z = _ at he
    rw [he]
    simp [ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv, side]
    ring
  · have he := (hd.mul hp).fderiv
    change fderiv ℝ (cut a d true n φ) z = _ at he
    rw [he]
    simp [ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv, side]
    ring

theorem bulk_limit (hF : IntegrableOn F (strip 1 T)) (a d : ℝ) (s : Bool) :
    Tendsto (fun n => ∫ z in strip 1 T, F z * side s (ramp n (gap a d z)))
      atTop (𝓝 (∫ z in strip 1 T, piece a d s F z)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => ‖F z‖) ?_ hF.norm ?_ ?_
  · intro n
    apply Integrable.aestronglyMeasurable
    apply strip_mul_continuous hF
    have hc := ((ramp_smooth n).comp (gap_smooth a d)).continuous
    cases s
    · exact continuous_const.sub hc
    · exact hc
  · intro n
    filter_upwards with z
    rw [norm_mul,Real.norm_of_nonneg (side_bdd s n _).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (side_bdd s n _).2
  · filter_upwards with z
    apply tendsto_const_nhds.congr'
    unfold piece
    split
    · next h =>
      filter_upwards [narrow.eventually (gt_mem_nhds h)] with n hn
      rw [ramp_right hn.le]
    · next h =>
      filter_upwards with n
      rw [ramp_left ((not_lt.mp h).trans (width_pos n).le)]


theorem cut_limit {g : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hF : IntegrableOn (weakFn U E Q φ) (strip 1 T))
    (hG : IntegrableOn (face d U E Q φ) (strip 1 T))
    (h : Layer a d T (face d U E Q φ) g) (s : Bool) :
    Tendsto (fun n => weak 1 T U E Q (cut a d s n φ)) atTop
      (𝓝 ((∫ z in strip 1 T, piece a d s (weakFn U E Q φ) z) +
        (∫ x, g x ∂dx 1) * (if s then 1 else -1))) := by
  refine ((bulk_limit hF a d s).add (Tendsto.mul_const _ h)).congr fun n => ?_
  have hc : Continuous (fun z => side s (ramp n (gap a d z))) := by
    have hp := ((ramp_smooth n).comp (gap_smooth a d)).continuous
    cases s
    · exact continuous_const.sub hp
    · exact hp
  have hi := strip_mul_continuous hF hc
  have hj := strip_mul_continuous hG (weight_cont a d n)
  change _ + _ * _ = ∫ z in strip 1 T, weakFn U E Q (cut a d s n φ) z
  rw [← integral_mul_const,← integral_add hi (Integrable.mul_const hj _)]
  exact integral_congr_ae (ae_of_all _ fun z => (cut_expansion hφ U E Q a d s n z).symm)

theorem weak_front {g : ℝ → ℝ} (hφ : IsTest 1 T φ)
    (hr : ∀ x ∈ Ioo (0:ℝ) 1, line a d x + 1 ≤ R)
    (hF : IntegrableOn (weakFn U E Q φ) (strip 1 R))
    (hG : IntegrableOn (face d U E Q φ) (strip 1 R))
    (h : Layer a d R (face d U E Q φ) g)
    (hw : ∀ ψ, IsTest 1 R ψ → ((∀ z, 0 ≤ φ z) → ∀ z, 0 ≤ ψ z) → weak 1 R U E Q ψ ≤ 0) :
    (∫ z in strip 1 R, piece a d false (weakFn U E Q φ) z) ≤ ∫ x, g x ∂dx 1 := by
  have ht := cut_limit hφ.1 hF hG h false
  simp only [Bool.false_eq_true,↓reduceIte,mul_neg_one,← sub_eq_add_neg] at ht
  apply sub_nonpos.mp
  refine le_of_tendsto ht ?_
  filter_upwards [narrow.eventually (gt_mem_nhds zero_lt_one)] with n hn
  exact hw _ (front_cut hφ (fun x hx =>
    (add_lt_add_right hn _).trans_le (hr x hx))) (fun h z => mul_nonneg (side_bdd false n _).1 (h z))

theorem weak_back {g : ℝ → ℝ} (hφ : IsTest 1 T φ)
    (hF : IntegrableOn (weakFn V E Q φ) (strip 1 T))
    (hG : IntegrableOn (face d V E Q φ) (strip 1 T))
    (h : Layer a d T (face d V E Q φ) g)
    (hw : ∀ ψ, IsTest 1 T ψ → tsupport ψ ⊆ {z | 0 < gap a d z} → weak 1 T V E Q ψ = 0) :
    (∫ z in strip 1 T, piece a d true (weakFn V E Q φ) z) = -(∫ x, g x ∂dx 1) := by
  have ht := cut_limit hφ.1 hF hG h true
  simp only [↓reduceIte,mul_one] at ht
  apply eq_neg_of_add_eq_zero_left
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n =>
    (hw _ (back_cut hφ a d n).1 (back_cut hφ a d n).2).symm)


def splice (a d : ℝ) (U V : Path) : Path :=
  fun t x => if 0 < gap a d (t,x) then V t x else U t x

theorem split_weak (hr : ∀ x ∈ Ioo (0:ℝ) 1, line a d x < R) (hrt : R ≤ T)
    (hu : IntegrableOn (weakFn U E Q φ) (strip 1 R))
    (hv : IntegrableOn (weakFn V E Q φ) (strip 1 T)) :
    weak 1 T (splice a d U V) E Q φ =
      (∫ z in strip 1 R, piece a d false (weakFn U E Q φ) z) +
      (∫ z in strip 1 T, piece a d true (weakFn V E Q φ) z) := by
  let A := {z | 0 < gap a d z}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (gap_smooth a d).continuous.measurable
  have hp : piece a d false (weakFn U E Q φ) = Aᶜ.indicator (weakFn U E Q φ) := by
    funext z
    by_cases h : 0 < gap a d z <;> simp [A,piece,side,h,indicator]
  have hq : piece a d true (weakFn V E Q φ) = A.indicator (weakFn V E Q φ) := by
    funext z
    by_cases h : 0 < gap a d z <;> simp [A,piece,side,h,indicator]
  have hi := hu.indicator hA.compl
  have hj := hv.indicator hA
  have hm : MeasurableSet (strip 1 R) := measurableSet_Ioo.prod measurableSet_Ioo
  have hk := (integrable_indicator_iff hm).mpr hi
  have hs : strip 1 R ⊆ strip 1 T := Set.prod_mono (Ioo_subset_Ioo le_rfl hrt) (Subset.refl _)
  rw [hp,hq,← integral_indicator hm,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := strip 1 T) (f := (strip 1 R).indicator (Aᶜ.indicator (weakFn U E Q φ)))
        (fun z hz => indicator_of_notMem (mt (@hs z) hz) _),
      ← integral_add hk.integrableOn hj]
  apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
  intro z hz
  by_cases h : 0 < gap a d z
  · simp [weakFn,splice,A,indicator,h]
  · have hR : z ∈ strip 1 R :=
      ⟨⟨hz.1.1,(sub_nonpos.mp (not_lt.mp h)).trans_lt (hr _ hz.2)⟩,hz.2⟩
    simp [weakFn,splice,A,indicator,h,hR]


variable {g : ℝ → ℝ}

theorem layer_error {n : ℕ} {A : ℝ → ℝ}
    (hx : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ line a d x ∧ line a d x + 2*width n ≤ T)
    (hi : IntegrableOn F (strip 1 T)) (hg : Integrable g (dx 1)) (hA : Integrable A (dx 1))
    (ha : ∀ᵐ x ∂dx 1, 0 ≤ A x ∧ ∀ t ∈ Ioo 0 T, gap a d (t,x) ∈ Icc (width n) (2*width n) →
      |F (t,x)-g x| ≤ A x) :
    |(∫ z in strip 1 T, F z * weight a d n z) - (∫ x, g x ∂dx 1)| ≤ ∫ x, A x ∂dx 1 := by
  have h := strip_mul_continuous hi (weight_cont a d n)
  have hm : volume.restrict (strip 1 T) = (dx T).prod (dx 1) := by
    rw [Measure.volume_eq_prod,strip,dx,dx,← Measure.prod_restrict]
  have : IsFiniteMeasure (dx 1) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx T) := by unfold dx; infer_instance
  rw [IntegrableOn,hm] at h
  rw [hm,integral_prod_symm _ h,← integral_sub h.integral_prod_right hg]
  refine (abs_integral_le_integral_abs).trans
    (integral_mono_ae (h.integral_prod_right.sub hg).abs hA ?_)
  filter_upwards [ha,h.prod_left_ae,
    show ∀ᵐ x ∂dx 1, x ∈ Ioo 0 1 from ae_restrict_mem measurableSet_Ioo] with x h₁ h₂ h₃
  have hw : Integrable (fun t => weight a d n (t,x)) (dx T) :=
    ((weight_cont a d n).comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have he (r : ℝ) : (∫ t, r * weight a d n (t,x) ∂dx T) = r := by
    rw [integral_const_mul,weight_mass (hx x h₃).1 (hx x h₃).2,mul_one]
  change |(∫ t, F (t,x) * weight a d n (t,x) ∂dx T) - g x| ≤ A x
  rw [← he (g x),← he (A x),← integral_sub h₂ (hw.const_mul _)]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae (h₂.sub (hw.const_mul _)).abs (hw.const_mul _) ?_)
  filter_upwards [show ∀ᵐ t ∂dx T, t ∈ Ioo 0 T from ae_restrict_mem measurableSet_Ioo] with t ht
  change |F (t,x) * weight a d n (t,x) - g x * weight a d n (t,x)| ≤ A x * weight a d n (t,x)
  rw [← sub_mul,abs_mul,abs_of_nonneg (weight_nonneg _ _ _ _)]
  by_cases hw' : weight a d n (t,x) = 0
  · simp [hw']
  exact mul_le_mul_of_nonneg_right (h₁.2 t ht (weight_support hw')) (weight_nonneg _ _ _ _)


def Rect (T : ℝ) := (Icc (0:ℝ) T ×ˢ Icc (0:ℝ) 1)
local notation "I" => Ioo (0:ℝ) 1

theorem continuous_layer
    (hx : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ line a d x ∧ line a d x + 1 ≤ T)
    (hc : ContinuousOn F (Rect T)) :
    Layer a d T F (fun x => F (line a d x,x)) := by
  have hk : IsCompact (Rect T) := isCompact_Icc.prod isCompact_Icc
  have hi : IntegrableOn F (strip 1 T) := (hc.integrableOn_compact hk).mono_set
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hm (x : ℝ) (h : x ∈ Icc (0:ℝ) 1) : (line a d x,x) ∈ Rect T :=
    ⟨⟨(hx x h).1,by linarith [(hx x h).2]⟩,h⟩
  have hg : Integrable (fun x => F (line a d x,x)) (dx 1) :=
    (hc.comp (f := fun x => (line a d x,x)) (by unfold line; fun_prop) hm).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hc) (ε/2) (half_pos hε)
  filter_upwards [narrow.eventually (gt_mem_nhds (lt_min hδ zero_lt_one))] with n hn
  obtain ⟨hδ',h₁⟩ := lt_min_iff.mp hn
  have hs (x : ℝ) (h : x ∈ I) : 0 ≤ line a d x ∧ line a d x + 2 * width n ≤ T :=
    ⟨(hx x (Ioo_subset_Icc_self h)).1,
      (add_le_add_right h₁.le _).trans (hx x (Ioo_subset_Icc_self h)).2⟩
  have : IsFiniteMeasure (dx 1) := by unfold dx; infer_instance
  rw [Real.dist_eq]
  refine (layer_error hs hi hg (integrable_const (ε/2)) ?_).trans_lt ?_
  · filter_upwards [show ∀ᵐ x ∂dx 1, x ∈ I from ae_restrict_mem measurableSet_Ioo] with x hxx
    have hxx' := Ioo_subset_Icc_self hxx
    refine ⟨(half_pos hε).le,?_⟩
    intro t ht hgap
    rw [← Real.dist_eq]
    apply le_of_lt
    refine h _ (show (t,x) ∈ Rect T from ⟨Ioo_subset_Icc_self ht,hxx'⟩) _ (hm x hxx') ?_
    rw [Prod.dist_eq,Real.dist_eq,dist_self]
    exact max_lt (by change |gap a d (t,x)| < δ
                     rw [abs_of_nonneg ((width_pos n).le.trans hgap.1)]
                     exact hgap.2.trans_lt hδ') hδ
  · rw [dx,setIntegral_const,Real.volume_real_Ioo_of_le zero_le_one,sub_zero,one_smul]
    exact half_lt_self hε


theorem layer_limit {Fₙ : ℕ → Test} {gₙ : ℕ → ℝ → ℝ} {B : ℕ → ℝ}
    (hx : ∀ x ∈ I, 0 ≤ line a d x ∧ line a d x + 1 ≤ T)
    (hi : IntegrableOn F (strip 1 T))
    (hi' : ∀ k, IntegrableOn (Fₙ k) (strip 1 T))
    (hg' : ∀ k, Integrable (gₙ k) (dx 1))
    (hf : Tendsto (fun k => ∫ z in strip 1 T, |Fₙ k z - F z|) atTop (𝓝 0))
    (hg : Tendsto (fun k => ∫ x, gₙ k x ∂dx 1) atTop (𝓝 (∫ x, g x ∂dx 1)))
    (hb : Tendsto B atTop (𝓝 0))
    (ha : ∀ᶠ n in atTop, ∀ k, ∃ A : ℝ → ℝ, Integrable A (dx 1) ∧
      (∫ x, A x ∂dx 1) ≤ B n ∧ ∀ᵐ x ∂dx 1, 0 ≤ A x ∧
      ∀ t ∈ Ioo 0 T, gap a d (t,x) ∈ Icc (width n) (2*width n) →
        |Fₙ k (t,x) - gₙ k x| ≤ A x) :
    Layer a d T F g := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [narrow.eventually (gt_mem_nhds zero_lt_one),
    hb.eventually (gt_mem_nhds hε),ha] with n hn hbn han
  have hw := weight_cont a d n
  obtain ⟨C,hC⟩ := (show IsCompact (Rect T) from isCompact_Icc.prod isCompact_Icc)
    |>.exists_bound_of_continuousOn hw.continuousOn
  have hlim : Tendsto (fun k => ∫ z in strip 1 T, Fₙ k z * weight a d n z)
      atTop (𝓝 (∫ z in strip 1 T, F z * weight a d n z)) := by
    apply Metric.tendsto_nhds.mpr
    intro r hr
    have ht := hf.mul_const C
    rw [zero_mul] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hr)] with k hk
    rw [Real.dist_eq,← integral_sub (strip_mul_continuous (hi' k) hw) (strip_mul_continuous hi hw)]
    refine (abs_integral_le_integral_abs.trans ?_).trans_lt hk
    rw [← integral_mul_const]
    refine integral_mono_ae
      ((Integrable.sub (strip_mul_continuous (hi' k) hw) (strip_mul_continuous hi hw)).abs)
      ((Integrable.sub (hi' k) hi).abs.mul_const _) ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet (strip 1 T) from
      measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
    change |Fₙ k z * weight a d n z - F z * weight a d n z| ≤ |Fₙ k z - F z| * C
    rw [← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hC _ ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩)
      (abs_nonneg _)
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (le_of_tendsto ((hlim.sub hg).abs) ?_) hbn
  filter_upwards with k
  obtain ⟨A,hA,hA',he⟩ := han k
  exact (layer_error (fun x h => ⟨(hx x h).1,
    (add_le_add_right hn.le _).trans (hx x h).2⟩) (hi' k) (hg' k) hA he).trans hA'


/-- Uniform control on the approximating paths suffices. No point value of
the spacetime limit is used to identify its normal trace. -/
theorem covered_layer {α : ℕ → Type*} [∀ k, Fintype (α k)] {W : ℕ → Path}
    {κ H K : ℝ} {P : (ℝ × ℝ) → State → ℝ}
    (hc : ∀ k, New12.FrontCover (α k) 1 κ (line a d) (W k))
    (hk : 0 < κ) (hK : 0 ≤ K) (hm : ∀ k, ∑ i, (hc k).m i ≤ H)
    (hx : ∀ x ∈ I, 0 < line a d x ∧ line a d x + 1 ≤ 8)
    (hP : ∀ k, ∀ x ∈ I, ∀ t ∈ Ioo (0:ℝ) 8,
      |P (t,x) (W k t x) - P (line a d x,x) (W k (line a d x) x)| ≤
        K * (|t-line a d x| + ‖W k (line a d x) x - W k t x‖))
    (hi : IntegrableOn F (strip 1 8))
    (hi' : ∀ k, IntegrableOn (fun z => P z (W k z.1 z.2)) (strip 1 8))
    (hg' : ∀ k, Integrable (fun x => P (line a d x,x) (W k (line a d x) x)) (dx 1))
    (hf : Tendsto (fun k => ∫ z in strip 1 8, |P z (W k z.1 z.2) - F z|) atTop (𝓝 0))
    (hg : Tendsto (fun k => ∫ x, P (line a d x,x) (W k (line a d x) x) ∂dx 1)
      atTop (𝓝 (∫ x, g x ∂dx 1))) :
    Layer a d 8 F g := by
  have hb := (narrow.add (((narrow.const_mul 4).div_const κ).mul_const H)).const_mul K
  simp only [mul_zero,zero_div,zero_mul,add_zero] at hb
  refine layer_limit (Fₙ := fun k z => P z (W k z.1 z.2))
    (gₙ := fun k x => P (line a d x,x) (W k (line a d x) x))
    (fun x h => ⟨(hx x h).1.le,(hx x h).2⟩) hi hi' hg' hf hg hb ?_
  have : IsFiniteMeasure (dx 1) := by unfold dx; infer_instance
  have hline (x : ℝ) (hx' : x ∈ I) : line a d x ∈ Ioo (0:ℝ) 8 :=
    ⟨(hx x hx').1,by linarith [(hx x hx').2]⟩
  filter_upwards with n k
  have hp : 0 < 2 * width n := mul_pos zero_lt_two (width_pos n)
  obtain ⟨A,hA,hA',ha⟩ := (hc k).envelope hk hp
    (fun x h => Ioo_subset_Icc_self (hline x h))
  refine ⟨fun x => K * (2 * width n + A x), ((integrable_const _).add hA).const_mul K,?_,?_⟩
  · rw [integral_const_mul, integral_add (integrable_const _) hA]
    have he : (∫ _ : ℝ, 2 * width n ∂dx 1) = 2 * width n := by
      rw [dx,setIntegral_const,Real.volume_real_Ioo_of_le zero_le_one,sub_zero,one_smul]
    rw [he]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hA'.trans
      (mul_le_mul_of_nonneg_left (hm k) (by positivity)))) hK
  · filter_upwards [ha,show ∀ᵐ x ∂dx 1, x ∈ I from ae_restrict_mem measurableSet_Ioo] with x hx' h
    have hn : 0 ≤ A x := (norm_nonneg _).trans (hx' _ (hline x h) (by simpa using hp.le))
    refine ⟨mul_nonneg hK (add_nonneg hp.le hn),?_⟩
    intro t ht ht'
    have he : |t-line a d x| ≤ 2 * width n := by
      change |gap a d (t,x)| ≤ _
      rw [abs_of_nonneg ((width_pos n).le.trans ht'.1)]
      exact ht'.2
    exact (hP k x h t ht).trans (mul_le_mul_of_nonneg_left (add_le_add he (hx' t ht he)) hK)


theorem product_test (hφ : IsTest 1 T φ) (hc : ∀ z ∈ tsupport φ, ContDiffAt ℝ 1 F z) :
    IsTestC1 1 T (fun z => F z * φ z) := by
  have hs : tsupport (fun z => F z * φ z) ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport φ)
    exact fun _ hz => subset_closure (right_ne_zero_of_mul hz)
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hφ.2.1.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans hφ.2.2⟩
  intro z
  by_cases hz : z ∈ tsupport φ
  · exact (hc z hz).mul hφ.toC1.1.contDiffAt
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with w hw
  change φ w = 0 at hw
  exact mul_eq_zero_of_right _ hw

theorem divergence {G : Test} (hT : 0 ≤ T) (hf : IsTestC1 1 T F) (hg : IsTestC1 1 T G) :
    (∫ z in strip 1 T, fderiv ℝ F z (1,0) + fderiv ℝ G z (0,1)) = 0 := by
  have hi : IntegrableOn (fun z => fderiv ℝ F z (1,0)) (strip 1 T) :=
    (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      ((hf.1.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn).mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hj : IntegrableOn (fun z => fderiv ℝ G z (0,1)) (strip 1 T) :=
    (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      ((hg.1.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn).mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hm : volume.restrict (strip 1 T) = (dx T).prod (dx 1) := by
    rw [Measure.volume_eq_prod,strip,dx,dx,← Measure.prod_restrict]
  have : IsFiniteMeasure (dx 1) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx T) := by unfold dx; infer_instance
  rw [integral_add hi hj,hm]
  rw [IntegrableOn,hm] at hi hj
  rw [integral_prod_symm _ hi,integral_prod _ hj]
  have hv (x : ℝ) : (∫ t, fderiv ℝ F (t,x) (1,0) ∂dx T) = 0 := by
    simpa using vertical_parts_c1 hT hf x
      (show AbsolutelyContinuousOnInterval (fun _ => (1:ℝ)) 0 T from
        contDiffOn_const.absolutelyContinuousOnInterval)
  have hh (t : ℝ) : (∫ x, fderiv ℝ G (t,x) (0,1) ∂dx 1) = 0 := by
    simpa using horizontal_parts zero_le_one hg t
      (show AbsolutelyContinuousOnInterval (fun _ => (1:ℝ)) 0 1 from
        contDiffOn_const.absolutelyContinuousOnInterval)
  simp [hv,hh]


theorem weak_local (hT : 0 ≤ T) (hφ : IsTest 1 T φ)
    (hc : ∀ z ∈ tsupport φ, ContDiffAt ℝ 1 (fun w : ℝ × ℝ => E (V w.1 w.2)) z ∧
      ContDiffAt ℝ 1 (fun w : ℝ × ℝ => Q (V w.1 w.2)) z ∧
      fderiv ℝ (fun w : ℝ × ℝ => E (V w.1 w.2)) z (1,0) +
        fderiv ℝ (fun w : ℝ × ℝ => Q (V w.1 w.2)) z (0,1) = 0) :
    weak 1 T V E Q φ = 0 := by
  let P : Test := fun w => E (V w.1 w.2)
  let W : Test := fun w => Q (V w.1 w.2)
  have hp := product_test (F := P) hφ (fun z hz => (hc z hz).1)
  have hw := product_test (F := W) hφ (fun z hz => (hc z hz).2.1)
  refine Eq.trans ?_ (divergence hT hp hw)
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ tsupport φ
  · have hd := (hφ.1.differentiable (by simp) z).hasFDerivAt
    have hx := (((hc z hz).1.differentiableAt one_ne_zero).hasFDerivAt.mul hd).fderiv
    have hy := (((hc z hz).2.1.differentiableAt one_ne_zero).hasFDerivAt.mul hd).fderiv
    change fderiv ℝ (fun w => P w * φ w) z = _ at hx
    change fderiv ℝ (fun w => W w * φ w) z = _ at hy
    rw [hx,hy]
    simp only [add_apply,smul_apply,smul_eq_mul]
    linear_combination -φ z * (hc z hz).2.2
  · have hp' : z ∉ tsupport (fun w => P w * φ w) :=
      fun h => hz (tsupport_mul_subset_right h)
    have hw' : z ∉ tsupport (fun w => W w * φ w) :=
      fun h => hz (tsupport_mul_subset_right h)
    rw [fderiv_of_notMem_tsupport ℝ hz,fderiv_of_notMem_tsupport ℝ hp',
      fderiv_of_notMem_tsupport ℝ hw']
    simp

theorem front_eq {g : ℝ → ℝ} (hφ : IsTest 1 T φ)
    (hr : ∀ x ∈ I, line a d x + 1 ≤ R)
    (hF : IntegrableOn (weakFn U E Q φ) (strip 1 R))
    (hG : IntegrableOn (face d U E Q φ) (strip 1 R))
    (h : Layer a d R (face d U E Q φ) g)
    (hw : ∀ ψ, IsTest 1 R ψ → weak 1 R U E Q ψ = 0) :
    (∫ z in strip 1 R, piece a d false (weakFn U E Q φ) z) = ∫ x, g x ∂dx 1 := by
  have ht := cut_limit hφ.1 hF hG h false
  simp only [Bool.false_eq_true,↓reduceIte,mul_neg_one,← sub_eq_add_neg] at ht
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  filter_upwards [narrow.eventually (gt_mem_nhds zero_lt_one)] with n hn
  exact (hw _ (front_cut hφ (fun x hx =>
    (add_lt_add_right hn _).trans_le (hr x hx)))).symm


variable {γ b : ℝ} {f : Profile}

structure Rear (γ a d T : ℝ) (V : Path) : Prop where
  cont : ContinuousOn (fun z : ℝ × ℝ => V z.1 z.2) (Rect T)
  phys : ∀ z ∈ Rect T, Physical γ (V z.1 z.2)
  euler : ∀ z ∈ strip 1 T, 0 < gap a d z →
    Tilt.SolvesAt γ (fun w => V w.1 w.2) (z.2,z.1)

structure Observable (γ : ℝ) (E Q : State → ℝ) : Prop where
  measE : Measurable E
  measQ : Measurable Q
  smoothE : ContDiffOn ℝ 1 E {u | Physical γ u}
  smoothQ : ContDiffOn ℝ 1 Q {u | Physical γ u}
  compat : ∀ u, Physical γ u → ∀ t x : State,
    t + fderiv ℝ (flux γ) u x = 0 → fderiv ℝ E u t + fderiv ℝ Q u x = 0

theorem row (hg : 1 < γ) (i : Fin 3) :
    Observable γ (fun u => u i) (fun u => flux γ u i) := by
  let p := (EuclideanSpace.proj i : State →L[ℝ] ℝ)
  refine ⟨p.continuous.measurable, p.continuous.measurable.comp (flux_measurable γ),
    p.contDiff.contDiffOn, p.contDiff.comp_contDiffOn ((flux_smooth γ).of_le (by simp)),?_⟩
  intro u hu t x ht
  have hf := ((flux_smooth γ).contDiffAt ((physical_open hg).mem_nhds hu)).differentiableAt
    (by simp)
  change fderiv ℝ p u t + fderiv ℝ (p ∘ flux γ) u x = 0
  rw [fderiv_comp u p.differentiableAt hf,p.fderiv,p.fderiv,
    ContinuousLinearMap.comp_apply,← map_add,ht,map_zero]

theorem ent (hg : 1 < γ) : Observable γ (entropy γ) (fun _ => 0) := by
  refine ⟨entropy_measurable _,measurable_const,(entropy_smooth hg).of_le (by simp),
    contDiffOn_const,?_⟩
  intro u hu t x ht
  rw [(euler_rows hg hu ht).1,fderiv_const_apply,zero_apply,zero_add]

theorem Rear.local_eq (h : Rear γ a d T V) (hg : 1 < γ) (hT : 0 ≤ T)
    (ho : Observable γ E Q) (hφ : IsTest 1 T φ) (hs : tsupport φ ⊆ {z | 0 < gap a d z}) :
    weak 1 T V E Q φ = 0 := by
  apply weak_local hT hφ
  intro z hz
  obtain ⟨hc,hp,he⟩ := h.euler z (hφ.2.2 hz) (hs hz)
  let W : (ℝ × ℝ) → State := fun w => V w.1 w.2
  have hn : {u | Physical γ u} ∈ 𝓝 (W z) := (physical_open hg).mem_nhds hp
  have hc' : ContDiffAt ℝ 1 W z := hc
  have hd := ho.smoothE.contDiffAt hn
  have hq := ho.smoothQ.contDiffAt hn
  refine ⟨hd.comp z hc',hq.comp z hc',?_⟩
  change fderiv ℝ (E ∘ W) z (1,0) + fderiv ℝ (Q ∘ W) z (0,1) = 0
  rw [fderiv_comp z (hd.differentiableAt one_ne_zero) (hc'.differentiableAt one_ne_zero),
      fderiv_comp z (hq.differentiableAt one_ne_zero) (hc'.differentiableAt one_ne_zero)]
  exact ho.compat _ hp _ _ he


def graph (a d : ℝ) (V : Path) : Profile := fun x => V (line a d x) x
def Trace (a d R : ℝ) (U : Path) (f : Profile) (E Q : State → ℝ) (φ : Test) : Prop :=
  Layer a d R (face d U E Q φ) (boundary a d f E Q φ)

theorem splice_weak (hg : 1 < γ) (hr : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ line a d x ∧ line a d x + 1 ≤ R)
    (hrt : R ≤ T) (hu : Admissible γ 1 R U) (hv : Rear γ a d T V)
    (ho : Observable γ E Q) (hφ : IsTest 1 T φ) (h : Trace a d R U f E Q φ) :
    let B := (∫ x, boundary a d f E Q φ x ∂dx 1) -
      (∫ x, boundary a d (graph a d V) E Q φ x ∂dx 1)
    ((∀ ψ, IsTest 1 R ψ → weak 1 R U E Q ψ = 0) → weak 1 T (splice a d U V) E Q φ = B) ∧
    ((∀ z, 0 ≤ φ z) → (∀ ψ, IsTest 1 R ψ → (∀ z, 0 ≤ ψ z) → weak 1 R U E Q ψ ≤ 0) →
      weak 1 T (splice a d U V) E Q φ ≤ B) := by
  have hx (x : ℝ) (h : x ∈ I) := (hr x (Ioo_subset_Icc_self h)).2
  have ht : 0 ≤ T := by
    obtain ⟨h₁,h₂⟩ := hr 0 (left_mem_Icc.mpr zero_le_one)
    linarith
  have hsub : strip 1 T ⊆ Rect T := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hk : IsCompact (Rect T) := isCompact_Icc.prod isCompact_Icc
  have he := ho.smoothE.continuousOn
  have hq := ho.smoothQ.continuousOn
  have hF : IntegrableOn (weakFn U E Q φ) (strip 1 R) :=
    weak_integrable hu ho.measE he ho.measQ hq hφ.1
  have hG : IntegrableOn (face d U E Q φ) (strip 1 R) :=
    strip_integrable hu (E := fun u => E u + d * Q u)
      (ho.measE.add (measurable_const.mul ho.measQ))
      (he.add (continuousOn_const.mul hq)) hφ.1.continuous
  have h₁ := he.comp hv.cont hv.phys
  have h₂ := hq.comp hv.cont hv.phys
  have hd (v : ℝ × ℝ) : Continuous (fun z => fderiv ℝ φ z v) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hj : ContinuousOn (weakFn V E Q φ) (Rect T) :=
    (h₁.mul (hd (1,0)).continuousOn).add (h₂.mul (hd (0,1)).continuousOn)
  have hi : ContinuousOn (face d V E Q φ) (Rect T) :=
    (h₁.add (continuousOn_const.mul h₂)).mul hφ.1.continuous.continuousOn
  have hv' := (hj.integrableOn_compact (μ := volume) hk).mono_set hsub
  have hq' : Trace a d T V (graph a d V) E Q φ :=
    continuous_layer (fun x h => ⟨(hr x h).1,(hr x h).2.trans hrt⟩) hi
  dsimp only
  rw [split_weak (fun x h => lt_of_lt_of_le (lt_add_one _) (hx x h)) hrt hF hv',
      weak_back hφ hv' ((hi.integrableOn_compact hk).mono_set hsub) hq'
        (fun _ hp => hv.local_eq hg ht ho hp),sub_eq_add_neg]
  exact ⟨fun hw => congrArg (· + _) (front_eq hφ hx hF hG h hw),
    fun hp hw => add_le_add (weak_front hφ hx hF hG h (fun ψ hψ hn => hw ψ hψ (hn hp))) le_rfl⟩


theorem boundary_pair {K : Set State} (hk : IsCompact K) (hkp : K ⊆ {u | Physical γ u})
    (hf : Integrable f (dx 1)) (hf' : ∀ᵐ x ∂dx 1, f x ∈ K)
    (hr : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ line a d x ∧ line a d x + 1 ≤ R)
    (hrt : R ≤ T) (hv : Rear γ a d T V) (ho : Observable γ E Q) (hφ : IsTest 1 T φ) :
    Integrable (boundary a d f E Q φ) (dx 1) ∧
      Integrable (boundary a d (graph a d V) E Q φ) (dx 1) := by
  let P := fun u => E u + d * Q u
  have hP : ContinuousOn P {u | Physical γ u} :=
    ho.smoothE.continuousOn.add (continuousOn_const.mul ho.smoothQ.continuousOn)
  have hm : Measurable P := ho.measE.add (measurable_const.mul ho.measQ)
  have hl : Continuous (fun x => (line a d x,x)) := by unfold line; fun_prop
  have hw := hφ.1.continuous.comp hl
  constructor
  · obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (hP.mono hkp)
    obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      hw.continuousOn
    have : IsFiniteMeasure (dx 1) := by unfold dx; infer_instance
    have hi : Integrable (P ∘ f) (dx 1) :=
      (integrable_const C).mono' (hm.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
        (hf'.mono fun x h => hC _ h)
    refine hi.mul_bdd hw.aestronglyMeasurable (c := D) ?_
    filter_upwards [show ∀ᵐ x ∂dx 1, x ∈ I from ae_restrict_mem measurableSet_Ioo] with x hx
    exact hD _ (Ioo_subset_Icc_self hx)
  · have hs (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : (line a d x,x) ∈ Rect T :=
      ⟨⟨(hr x hx).1,by linarith [(hr x hx).2]⟩,hx⟩
    exact (((hP.comp hv.cont hv.phys).comp hl.continuousOn hs).mul
      hw.continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self

def HasTrace (γ a d R : ℝ) (U : Path) (f : Profile) (φ : Test) :=
  (∀ i : Fin 3, Trace a d R U f (fun u => u i) (fun u => flux γ u i) φ) ∧
    Trace a d R U f (entropy γ) (fun _ => 0) φ


open JumpDefect12 in
theorem green {K : Set State} {B : ℝ} (hg : 1 < γ) (hd : d = 1/chi γ b)
    (hr : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ line a d x ∧ line a d x + 1 ≤ R)
    (hrt : R ≤ T) (hu : Admissible γ 1 R U) (hv : Rear γ a d T V)
    (hk : IsCompact K) (hkp : K ⊆ {u | Physical γ u})
    (hf : Integrable f (dx 1)) (hf' : ∀ᵐ x ∂dx 1, f x ∈ K)
    (hφ : IsTest 1 T φ) (hB : ∀ z, |φ z| ≤ B)
    (htr : HasTrace γ a d R U f φ)
    (hi : Integrable (fun x => cost γ b (f x) (graph a d V x)) (dx 1)) :
    let W := splice a d U V
    let J := (∫ x, cost γ b (f x) (graph a d V x) ∂dx 1) * B
    (∀ i : Fin 3, |weak 1 T W (fun u => u i) (fun u => flux γ u i) φ| ≤ J) ∧
    ((∀ z, 0 ≤ φ z) → weak 1 T W (entropy γ) (fun _ => 0) φ ≤ J) := by
  dsimp only
  rw [← integral_mul_const]
  have hn (x : ℝ) : 0 ≤ cost γ b (f x) (graph a d V x) :=
    add_nonneg dist_nonneg (le_max_right _ _)
  constructor
  · intro i
    obtain ⟨h₁,h₂⟩ := boundary_pair hk hkp hf hf' hr hrt hv (row hg i) hφ
    rw [(splice_weak hg hr hrt hu hv (row hg i) hφ (htr.1 i)).1 (hu.2.2.1 i),
      ← integral_sub h₁ h₂]
    refine abs_integral_le_integral_abs.trans (integral_mono (h₁.sub h₂).abs (hi.mul_const B) ?_)
    intro x
    dsimp only [boundary]
    rw [← sub_mul,abs_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hB (line a d x,x)) (hn x))
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine le_trans ?_ (le_add_of_nonneg_right (le_max_right _ _))
    rw [dist_eq_norm_sub,hd]
    exact PiLp.norm_apply_le (gammaFlux γ b (f x) - gammaFlux γ b (graph a (1/chi γ b) V x)) i
  · intro hp
    obtain ⟨h₁,h₂⟩ := boundary_pair hk hkp hf hf' hr hrt hv (ent hg) hφ
    have he (ψ : Test) (hψ : IsTest 1 R ψ) (hn' : ∀ z, 0 ≤ ψ z) :
        weak 1 R U (entropy γ) (fun _ => 0) ψ ≤ 0 := by
      simpa only [weak,zero_mul,add_zero] using entropy_distribution hg hu hψ hn'
    refine ((splice_weak hg hr hrt hu hv (ent hg) hφ htr.2).2 hp he).trans ?_
    rw [← integral_sub h₁ h₂]
    apply integral_mono (h₁.sub h₂) (hi.mul_const B)
    intro x
    simp only [Pi.sub_apply,boundary,mul_zero,add_zero,← sub_mul]
    have hx : entropy γ (f x) - entropy γ (graph a d V x) ≤ cost γ b (f x) (graph a d V x) :=
      (le_max_left _ _).trans (le_add_of_nonneg_left dist_nonneg)
    refine (mul_le_mul_of_nonneg_right hx (hp _)).trans ?_
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB _)) (hn x)

end Glass.Green12

