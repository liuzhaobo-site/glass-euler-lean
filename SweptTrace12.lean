import BackGreen12
import SweptLayer12

/-! Transfer the swept layer bound to the limit without assuming that the
finite path representatives are jointly measurable. Only their horizontal
slices and graph sections are integrated. -/
noncomputable section
open Set MeasureTheory Filter Metric Real
open scoped ContDiff Topology
namespace Glass.Green12
open Evolution12 Evolution12.Run Evolution12.Run.Swept FinishStrip12
variable {γ b a c C D H S R T : ℝ} {f : Profile} {U : Path} {W : ℕ → Path}
  {E Q : State → ℝ} {φ F : Test} {g A : ℝ → ℝ}

local notation "I" => Ioo (0:ℝ) 1

theorem prod_meas (R : ℝ) : volume.restrict (strip 1 R) = (dx R).prod (dx 1) := by
  rw [Measure.volume_eq_prod,strip,dx,dx,← Measure.prod_restrict]

theorem layer_weighted {n : ℕ} {d : ℝ}
    (hx : ∀ x ∈ I, 0 ≤ line a d x ∧ line a d x + 2*width n ≤ R)
    (hg : Integrable g (dx 1)) :
    IntegrableOn (fun z => g z.2 * weight a d n z) (strip 1 R) ∧
      (∫ z in strip 1 R, g z.2 * weight a d n z) = ∫ x, g x ∂dx 1 := by
  have : IsFiniteMeasure (dx 1) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx R) := by unfold dx; infer_instance
  have hi : IntegrableOn (fun z => g z.2) (strip 1 R) := by
    rw [IntegrableOn,prod_meas]
    exact hg.comp_snd _
  have hj := strip_mul_continuous hi (weight_cont a d n)
  refine ⟨hj,?_⟩
  rw [IntegrableOn,prod_meas] at hj
  rw [prod_meas,integral_prod_symm _ hj]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ x ∂dx 1, x ∈ I from ae_restrict_mem measurableSet_Ioo] with x h
  rw [integral_const_mul,weight_mass (hx x h).1 (hx x h).2,mul_one]

theorem section_bound {n : ℕ} {d J L : ℝ}
    (hx : ∀ x ∈ I, 0 ≤ line a d x ∧ line a d x + 2*width n ≤ R)
    (hi : IntegrableOn F (strip 1 R)) (hg : Integrable g (dx 1))
    (hA : Integrable A (dx 1))
    (hw : ∀ z ∈ strip 1 R, weight a d n z ≤ L)
    (he : ∀ t ∈ Ioo 0 R, ∃ e : ℝ → ℝ, Integrable e (dx 1) ∧ (∀ x, 0 ≤ e x) ∧
      (∫ x, e x ∂dx 1) ≤ J ∧ ∀ᵐ x ∂dx 1, weight a d n (t,x) ≠ 0 →
        |F (t,x) - g x| ≤ A x + e x)
    (hL : 0 ≤ L) :
    |(∫ z in strip 1 R, F z * weight a d n z) - (∫ x, g x ∂dx 1)| ≤
      (∫ x, A x ∂dx 1) + (∫ _ : ℝ, J*L ∂dx R) := by
  have : IsFiniteMeasure (dx 1) := by unfold dx; infer_instance
  have : IsFiniteMeasure (dx R) := by unfold dx; infer_instance
  obtain ⟨hg₁,hg₂⟩ := layer_weighted hx hg
  obtain ⟨ha₁,ha₂⟩ := layer_weighted hx hA
  have hf := strip_mul_continuous hi (weight_cont a d n)
  have hAbs : IntegrableOn (fun z => |F z * weight a d n z - g z.2 * weight a d n z|)
      (strip 1 R) := (Integrable.sub hf hg₁).abs
  have hh : Integrable (fun z => |F z * weight a d n z - g z.2 * weight a d n z| -
      A z.2 * weight a d n z) (volume.restrict (strip 1 R)) := Integrable.sub hAbs ha₁
  rw [← hg₂,← integral_sub hf hg₁,← ha₂]
  refine abs_integral_le_integral_abs.trans ?_
  rw [add_comm,← sub_le_iff_le_add,← integral_sub hAbs ha₁]
  rw [prod_meas] at hh ⊢
  rw [integral_prod _ hh]
  refine integral_mono_ae hh.integral_prod_left (integrable_const _) ?_
  filter_upwards [hh.prod_right_ae,show ∀ᵐ t ∂dx R, t ∈ Ioo 0 R from
    ae_restrict_mem measurableSet_Ioo] with t ht ht'
  obtain ⟨e,hei,hen,he',he₁⟩ := he t ht'
  refine (integral_mono_ae ht (hei.mul_const L) ?_).trans ?_
  · filter_upwards [he₁,show ∀ᵐ x ∂dx 1, x ∈ I from ae_restrict_mem measurableSet_Ioo] with x h₁ h₂
    change |F (t,x)*weight a d n (t,x) - g x * weight a d n (t,x)| -
      A x * weight a d n (t,x) ≤ e x * L
    by_cases hz : weight a d n (t,x) = 0
    · simpa only [hz,mul_zero,sub_zero,abs_zero] using mul_nonneg (hen x) hL
    rw [← sub_mul,abs_mul,abs_of_nonneg (weight_nonneg _ _ _ _),← sub_mul]
    exact (mul_le_mul_of_nonneg_right (show |F (t,x)-g x|-A x ≤ e x by linarith only [h₁ hz])
      (weight_nonneg _ _ _ _)).trans (mul_le_mul_of_nonneg_left (hw _ ⟨ht',h₂⟩) (hen x))
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right he' hL


/-- The horizontal and graph errors are independent. In particular, this
condition never reads the value assigned to the limiting path on the graph. -/
def Captured (γ b a : ℝ) (U : Path) (f : Profile) : Prop :=
  ∃ D : ℝ, ∀ h : ℝ, 0 < h → ∀ ε : ℝ, 0 < ε →
    ∃ A : ℝ → ℝ, Integrable A (dx 1) ∧ (∫ x, A x ∂dx 1) ≤ D*h+ε ∧
    ∀ t ∈ Ioo (0:ℝ) (a+8), ∃ e : ℝ → ℝ,
      Integrable e (dx 1) ∧ (∀ x, 0 ≤ e x) ∧ (∫ x, e x ∂dx 1) ≤ ε ∧
      ∀ x ∈ I, gap (a+6) (d γ b) (t,x) ∈ Icc 0 h → ‖U t x-f x‖ ≤ A x+e x

theorem shifted_gap (γ b a t x : ℝ) :
    gap (a+6) (d γ b) (t,x) = (t-a)-wallTime γ b x := by
  unfold gap d wallTime line
  ring

theorem from_runs {K : Set (ℝ × ℝ × ℝ)} (hg : 1 < γ) (hb : 0 < b)
    (hK : IsCompact K) (hs : 0 ≤ S)
    (hr : ∀ n, ∃ (G : FrontHistory) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
        (δ C M B : ℝ) (m : ℕ) (r : Run G ι γ 1 δ C S K m),
      r.total ≤ H ∧ r.Fast b ∧ G.Evolves γ δ M B S K (reference γ) (W n))
    (hW : ∀ n t, t ∈ Ioo (0:ℝ) 8 → Integrable (W n t) (dx 1))
    (hu : ∀ t ∈ Ioo (0:ℝ) (a+8), Integrable (U t) (dx 1))
    (hi : ∀ n, Integrable (graph 6 (d γ b) (W n)) (dx 1))
    (hf : Integrable f (dx 1))
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Ioo (6:ℝ) 8, l1 1 (W n t) (U (a+t)) < ε)
    (ht : Tendsto (fun n => l1 1 (graph 6 (d γ b) (W n)) f) atTop (𝓝 0)) :
    Captured γ b a U f := by
  obtain ⟨D,hD,hd⟩ := Swept.envelope hg hK
  have hc := chi_pos hg b
  have hR : 0 ≤ rate γ b S := by unfold rate; positivity
  refine ⟨D*rate γ b S*H,?_⟩
  intro h hh ε hε
  obtain ⟨n,hn,hn'⟩ := ((hl ε hε).and (ht.eventually (gt_mem_nhds hε))).exists
  obtain ⟨G,ι,fi,de,δ,C,M,B,m,r,hr₁,hr₂,hr₃⟩ := hr n
  obtain ⟨A,hA,_,hA',ha⟩ := hd hb hs hh.le hr₂ hr₃
  let W' := graph 6 (d γ b) (W n)
  refine ⟨fun x => A x + ‖W' x - f x‖,hA.add ((hi n).sub hf).norm,?_,?_⟩
  · have hWi : Integrable (fun x => ‖W' x-f x‖) (dx 1) := ((hi n).sub hf).norm
    rw [integral_add hA hWi]
    refine add_le_add ?_ hn'.le
    refine hA'.trans ?_
    rw [mul_assoc (D*_),mul_comm H]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr₁ hh.le) (by positivity)
  intro t htime
  by_cases hta : 6 < t-a
  · have htx : t-a ∈ Ioo (0:ℝ) 8 := ⟨by linarith,by linarith [htime.2]⟩
    refine ⟨fun x => ‖W n (t-a) x-U t x‖,((hW n _ htx).sub (hu _ htime)).norm,
      fun _ => norm_nonneg _,?_,?_⟩
    · have he := hn (t-a) ⟨hta,htx.2⟩
      rw [show a+(t-a) = t by ring] at he
      exact he.le
    intro x hx ht'
    rw [shifted_gap] at ht'
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (U t x) (W n (t-a) x) (f x)
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (W n (t-a) x) (W' x) (f x)
    have h₃ : ‖W' x - W n (t-a) x‖ ≤ A x := ha x hx (t-a) htx ht'
    rw [norm_sub_rev (U t x) (W n (t-a) x)] at h₁
    rw [norm_sub_rev (W n (t-a) x) (W' x)] at h₂
    linarith only [h₁,h₂,h₃]
  refine ⟨fun _ => 0,integrable_zero _ _ _,fun _ => le_rfl,by rw [integral_zero]; exact hε.le,?_⟩
  intro x hx ht'
  rw [shifted_gap] at ht'
  have hw : 6 < wallTime γ b x :=
    lt_add_of_pos_right _ (mul_pos (by positivity) (sub_pos.mpr hx.2))
  exact (hta (hw.trans_le (sub_nonneg.mp ht'.1))).elim


theorem test_lip {K : Set State} {d : ℝ} (hg : 1 < γ) (hk : IsCompact K)
    (hp : K ⊆ {u | Physical γ u}) (ho : Observable γ E Q) (hφ : IsTest 1 T φ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t s x : ℝ, (t,x) ∈ Rect R → (s,x) ∈ Rect R →
      ∀ u ∈ K, ∀ v ∈ K,
      |(E u + d * Q u) * φ (t,x) - (E v + d * Q v) * φ (s,x)| ≤
        C * (|t-s| + ‖u-v‖) := by
  let P : (ℝ × ℝ) × State → ℝ := fun z => (E z.2 + d * Q z.2) * φ z.1
  let Ω : Set ((ℝ × ℝ) × State) := univ ×ˢ {u | Physical γ u}
  have hd : ContDiffOn ℝ 1 P Ω := by
    have he : ContDiffOn ℝ 1 (E ∘ Prod.snd) Ω :=
      ho.smoothE.comp contDiffOn_snd (fun _ h => h.2)
    have hq : ContDiffOn ℝ 1 (Q ∘ Prod.snd) Ω :=
      ho.smoothQ.comp contDiffOn_snd (fun _ h => h.2)
    exact (he.add (contDiffOn_const.mul hq)).mul (hφ.toC1.1.comp contDiff_fst).contDiffOn
  have hsub : Rect R ×ˢ K ⊆ Ω := Set.prod_mono (subset_univ _) hp
  have hconv : Convex ℝ Ω := convex_univ.prod (physical_convex hg)
  have hcompact : IsCompact (Rect R ×ˢ K) := (isCompact_Icc.prod isCompact_Icc).prod hk
  obtain ⟨C,hC⟩ := ((hd.locallyLipschitzOn hconv).mono hsub).exists_lipschitzOnWith_of_compact hcompact
  refine ⟨C,C.coe_nonneg,?_⟩
  intro t s x ht hs u hu v hv
  have hx := hC.dist_le_mul ((t,x),u) ⟨ht,hu⟩ ((s,x),v) ⟨hs,hv⟩
  rw [Real.dist_eq,Prod.dist_eq,Prod.dist_eq,Real.dist_eq,dist_self,dist_eq_norm_sub] at hx
  refine hx.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  exact max_le (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (add_nonneg (abs_nonneg _) (norm_nonneg _))) (le_add_of_nonneg_left (abs_nonneg _))

theorem captured_estimate {n : ℕ} {L : ℝ}
    (hg : 1 < γ) (hb : 0 < b) (ha : 0 ≤ a) (hn : 2*width n < 1)
    (hi : IntegrableOn F (strip 1 (a+8))) (hgi : Integrable g (dx 1))
    (hC : 0 ≤ C)
    (hp : ∀ t ∈ Ioo (0:ℝ) (a+8), ∀ᵐ x ∂dx 1,
      |F (t,x)-g x| ≤ C * (|gap (a+6) (d γ b) (t,x)| + ‖U t x-f x‖))
    (hw : ∀ z ∈ strip 1 (a+8), weight (a+6) (d γ b) n z ≤ L)
    (hL : 0 ≤ L)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ A : ℝ → ℝ, Integrable A (dx 1) ∧
      (∫ x, A x ∂dx 1) ≤ D*(2*width n)+ε ∧
      ∀ t ∈ Ioo (0:ℝ) (a+8), ∃ e : ℝ → ℝ,
        Integrable e (dx 1) ∧ (∀ x, 0 ≤ e x) ∧ (∫ x, e x ∂dx 1) ≤ ε ∧
        ∀ x ∈ I, gap (a+6) (d γ b) (t,x) ∈ Icc 0 (2*width n) → ‖U t x-f x‖ ≤ A x+e x) :
    |(∫ z in strip 1 (a+8), F z * weight (a+6) (d γ b) n z) - (∫ x, g x ∂dx 1)| ≤
      C * (2*width n + D*(2*width n)) := by
  have hx (x : ℝ) (h : x ∈ I) := bounds hg hb a ha x (Ioo_subset_Icc_self h)
  have hs (x : ℝ) (h : x ∈ I) :
      0 ≤ line (a+6) (d γ b) x ∧ line (a+6) (d γ b) x + 2*width n ≤ a+8 :=
    ⟨(hx x h).1,(add_le_add_right hn.le _).trans (hx x h).2⟩
  have : IsFiniteMeasure (dx 1) := by unfold dx; infer_instance
  have hl : Tendsto (fun ε : ℝ => C*(2*width n + (D*(2*width n)+ε)) + (a+8)*(C*ε*L))
      (𝓝[>] 0) (𝓝 (C*(2*width n + D*(2*width n)))) := by
    have ht : Continuous (fun ε : ℝ => C*(2*width n + (D*(2*width n)+ε)) + (a+8)*(C*ε*L)) :=
      by fun_prop
    simpa using (ht.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨A,hA,hA',he⟩ := hc ε hε
  let A' := fun x => C*(2*width n + A x)
  have hi' : Integrable A' (dx 1) := ((integrable_const _).add hA).const_mul _
  refine (section_bound (J := C*ε) hs hi hgi hi' hw ?_ hL).trans ?_
  · intro t ht
    obtain ⟨e,hei,hen,he₁,he₂⟩ := he t ht
    refine ⟨fun x => C*e x,hei.const_mul _,fun x => mul_nonneg hC (hen x),?_,?_⟩
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left he₁ hC
    filter_upwards [hp t ht,show ∀ᵐ x ∂dx 1, x ∈ I from ae_restrict_mem measurableSet_Ioo] with x h₁ h₂
    intro hw'
    have h₃ := weight_support hw'
    have h₄ := (width_pos n).le.trans h₃.1
    refine h₁.trans ?_
    unfold A'
    rw [abs_of_nonneg h₄,← mul_add,add_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add h₃.2 (he₂ x h₂ ⟨h₄,h₃.2⟩)) hC
  · unfold A'
    rw [integral_const_mul,integral_add (integrable_const _) hA]
    have h₁ : (∫ _ : ℝ, 2*width n ∂dx 1) = 2*width n := by
      rw [dx,setIntegral_const,Real.volume_real_Ioo_of_le zero_le_one,sub_zero,one_smul]
    have h₂ : (∫ _ : ℝ, C*ε*L ∂dx (a+8)) = (a+8)*(C*ε*L) := by
      rw [dx,setIntegral_const,Real.volume_real_Ioo_of_le (by linarith),sub_zero,smul_eq_mul]
    rw [h₁,h₂]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hA') hC) le_rfl


theorem Captured.trace (h : Captured γ b a U f) (hg : 1 < γ) (hb : 0 < b)
    (ha : 0 ≤ a) (hu : Admissible γ 1 (a+8) U)
    {K : Set State} (hk : IsCompact K) (hp : K ⊆ {u | Physical γ u})
    (hf : Integrable f (dx 1)) (hf' : ∀ᵐ x ∂dx 1, f x ∈ K)
    (ho : Observable γ E Q) (hφ : IsTest 1 (a+12) φ) :
    Trace (a+6) (d γ b) (a+8) U f E Q φ := by
  obtain ⟨P,hP,hp',ht⟩ := hu.2.1
  obtain ⟨D,hd⟩ := h
  obtain ⟨C,hC,hL⟩ := test_lip (d := d γ b) hg (hk.union hP) (union_subset hp hp') ho hφ (a+8)
  let F := face (d γ b) U E Q φ
  let g := boundary (a+6) (d γ b) f E Q φ
  have hi : IntegrableOn F (strip 1 (a+8)) :=
    strip_integrable hu (E := fun u => E u + d γ b * Q u)
      (ho.measE.add (measurable_const.mul ho.measQ))
      (ho.smoothE.continuousOn.add (continuousOn_const.mul ho.smoothQ.continuousOn)) hφ.1.continuous
  have hgi : Integrable g (dx 1) := by
    let Y := fun u => E u + d γ b * Q u
    have hY : ContinuousOn Y {u | Physical γ u} :=
      ho.smoothE.continuousOn.add (continuousOn_const.mul ho.smoothQ.continuousOn)
    have hm : Measurable Y := ho.measE.add (measurable_const.mul ho.measQ)
    have hl : Continuous (fun x => (line (a+6) (d γ b) x,x)) := by unfold line; fun_prop
    have hw := hφ.1.continuous.comp hl
    obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn (hY.mono hp)
    obtain ⟨J,hJ⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      hw.continuousOn
    have : IsFiniteMeasure (dx 1) := by unfold dx; infer_instance
    have hh : Integrable (Y ∘ f) (dx 1) :=
      (integrable_const M).mono' (hm.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
        (hf'.mono fun x h => hM _ h)
    refine hh.mul_bdd hw.aestronglyMeasurable (c := J) ?_
    filter_upwards [show ∀ᵐ x ∂dx 1, x ∈ I from ae_restrict_mem measurableSet_Ioo] with x hx
    exact hJ _ (Ioo_subset_Icc_self hx)
  have htest (t : ℝ) (htt : t ∈ Ioo (0:ℝ) (a+8)) : ∀ᵐ x ∂dx 1,
      |F (t,x)-g x| ≤ C*(|gap (a+6) (d γ b) (t,x)| + ‖U t x-f x‖) := by
    filter_upwards [hf',ht t (Ioo_subset_Icc_self htt),
      show ∀ᵐ x ∂dx 1, x ∈ I from ae_restrict_mem measurableSet_Ioo] with x h₁ h₂ hx
    have hh := bounds hg hb a ha x (Ioo_subset_Icc_self hx)
    exact hL t (line (a+6) (d γ b) x) x ⟨Ioo_subset_Icc_self htt,Ioo_subset_Icc_self hx⟩
      ⟨⟨hh.1,by linarith [hh.2]⟩,Ioo_subset_Icc_self hx⟩ _ (Or.inr h₂) _ (Or.inl h₁)
  have hlim := (narrow.add (narrow.const_mul D)).const_mul C
  simp only [mul_zero,add_zero] at hlim
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε),
    narrow.eventually (gt_mem_nhds zero_lt_one)] with n hn h₁
  obtain ⟨L,hw⟩ := (show IsCompact (Rect (a+8)) from isCompact_Icc.prod isCompact_Icc)
    |>.exists_bound_of_continuousOn (weight_cont (a+6) (d γ b) n).continuousOn
  have hw' (z : ℝ × ℝ) (h : z ∈ strip 1 (a+8)) : weight (a+6) (d γ b) n z ≤ max 0 L :=
    ((le_abs_self _).trans (hw _ ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩)).trans
      (le_max_right _ _)
  rw [Real.dist_eq]
  exact (captured_estimate hg hb ha h₁ hi hgi hC htest hw' (le_max_left _ _)
    (hd _ (mul_pos zero_lt_two (width_pos n)))).trans_lt hn

theorem Captured.hasTrace (h : Captured γ b a U f) (hg : 1 < γ) (hb : 0 < b)
    (ha : 0 ≤ a) (hu : Admissible γ 1 (a+8) U)
    {K : Set State} (hk : IsCompact K) (hp : K ⊆ {u | Physical γ u})
    (hf : Integrable f (dx 1)) (hf' : ∀ᵐ x ∂dx 1, f x ∈ K)
    (hφ : IsTest 1 (a+12) φ) :
    HasTrace γ (a+6) (d γ b) (a+8) U f φ :=
  ⟨fun i => h.trace hg hb ha hu hk hp hf hf' (row hg i) hφ,
    h.trace hg hb ha hu hk hp hf hf' (ent hg) hφ⟩


open New12 New12.Trains IncidentStrip12

theorem captured_bound {γ : ℝ} (hg : 1 < γ) :
    ∃ ε L : ℝ, 0 < ε ∧ 0 < L ∧
    ∀ {n : ℕ} {a ρ b c C : ℝ} {f : Profile} {q v : Tilt.Plane → ℝ} {U : Path},
    0 ≤ a → 0 < n → 0 < b → b ≤ 1/8 → 0 < ρ → ρ ≤ ε → Near 1 (reference γ) ρ f →
    Small n γ b f →
    MatchedGrid γ b c (pairs n γ f) (IncidentStrip12.Q n γ b f) (IncidentStrip12.V n γ b f) (IncidentStrip12.S n γ b f) →
    ‖adjacent (IncidentStrip12.S n γ b f)‖ ≤ 1 →
    Finished γ b C (IncidentStrip12.Q n γ b f) (IncidentStrip12.V n γ b f) (IncidentStrip12.S n γ b f) q v →
    Admissible γ 1 (a+8) U → Captured γ b a U f →
    ∀ {φ : Test} {B : ℝ}, IsTest 1 (a+12) φ → (∀ z, |φ z| ≤ B) →
    let W := joined γ b a U q v (IncidentStrip12.S n γ b f)
    let J := L*(ρ+‖adjacent (IncidentStrip12.S n γ b f)‖)/(n+1:ℝ) * B
    (∀ i : Fin 3, |weak 1 (a+12) W (fun u => u i) (fun u => flux γ u i) φ| ≤ J) ∧
    ((∀ z, 0 ≤ φ z) → weak 1 (a+12) W (entropy γ) (fun _ => 0) φ ≤ J) := by
  obtain ⟨ε,L,hε,hL,he⟩ := joined_bound hg
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨r,hr,hk⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((physical_open hg).mem_nhds (show reference γ ∈ {u | Physical γ u} from hp))
  refine ⟨min ε r,L,lt_min hε hr,hL,?_⟩
  intro n a ρ b c C f q v U ha hn hb hb' hρ hρ' hf hs gm ht H hu hc φ B hφ hB
  refine he ha hn hb hb' hρ (hρ'.trans (min_le_left _ _)) hf hs gm ht H hu hφ hB
    (hc.hasTrace hg hb ha hu (isCompact_closedBall _ _) hk hf.1 ?_ hφ)
  filter_upwards [near_ae hρ.le hf] with x hx
  rw [mem_closedBall,dist_eq_norm_sub]
  exact hx.trans (hρ'.trans (min_le_right _ _))

end Glass.Green12


