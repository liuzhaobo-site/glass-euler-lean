import TraceClass12
import JumpZoom12
import Paper.Sections.FrontBudget
import Paper.Sections.SliceLimit


/-! A single countable family suffices for all spatial jump traces
simultaneously. Finer classes use the same coarse tracking curve as
their split point; no measurability of that selection is needed. -/
noncomputable section
open Set MeasureTheory Filter TopologicalSpace
open scoped Topology NNReal
namespace Glass.JumpSign12

variable {L T t x ε : ℝ} {u v : State} {f : Profile} {U : Path}

def SpatialTrace (L : ℝ) (f : Profile) (x : ℝ) (u v : State) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a b, 0 ≤ a ∧ b ≤ L ∧ SplitAt L a b ε u v f x

abbrev Code := ℚ × ℚ × ℚ × ℕ × ℕ
namespace Code
def a (i : Code) : ℝ := i.1
def b (i : Code) : ℝ := i.2.1
def δ (i : Code) : ℝ := i.2.2.1
def l (i : Code) := denseSeq State i.2.2.2.1
def r (i : Code) := denseSeq State i.2.2.2.2

def valid (i : Code) (L : ℝ) : Prop :=
  0 ≤ i.a ∧ i.b ≤ L ∧ 2*i.δ < ‖i.l-i.r‖

def reads (i : Code) (L : ℝ) (f : Profile) (x : ℝ) :=
  SplitAt L i.a i.b i.δ i.l i.r f x

theorem curves (hU : TimeLip L T U) :
    ∃ Y : Code → ℝ → ℝ, (∀ i, ∃ D : ℝ≥0, LipschitzWith D (Y i)) ∧
      ∀ i, i.valid L → ∀ t ∈ Icc 0 T, ∀ x, i.reads L (U t) x → Y i t = x := by
  have h (i : Code) : ∃ (Y : ℝ → ℝ) (D : ℝ≥0), LipschitzWith D Y ∧
      (i.valid L → ∀ t ∈ Icc 0 T, ∀ x, i.reads L (U t) x → Y t = x) := by
    by_cases hi : i.valid L
    · obtain ⟨Y,D,hY,h⟩ := split_curve hi.1 hi.2.1 hi.2.2 hU
      exact ⟨Y,D,hY,fun _ => h⟩
    exact ⟨fun _ => 0,0,LipschitzWith.of_dist_le_mul (by intros; simp),fun h => (hi h).elim⟩
  choose Y D hY h' using h
  exact ⟨Y,fun i => ⟨D i,hY i⟩,h'⟩

theorem approximate (h : SpatialTrace L f x u v) (hne : u ≠ v) (hε : 0 < ε) :
    ∃ i : Code, i.valid L ∧ i.reads L f x ∧
      ∀ (g : Profile) y, i.reads L g y → SplitAt L i.a i.b ε u v g y := by
  have hpos : 0 < ‖u-v‖ := norm_sub_pos_iff.mpr hne
  obtain ⟨d,hd,hd'⟩ := exists_rat_btwn (lt_min (half_pos hε) (div_pos hpos (by norm_num : (0:ℝ)<4)))
  obtain ⟨a,b,ha,hb,h₀⟩ := h _ (half_pos hd)
  obtain ⟨a',ha',hax⟩ := exists_rat_btwn h₀.1.1
  obtain ⟨b',hxb,hb'⟩ := exists_rat_btwn h₀.1.2
  obtain ⟨m,hm⟩ := (denseRange_denseSeq State).exists_dist_lt u (half_pos hd)
  obtain ⟨n,hn⟩ := (denseRange_denseSeq State).exists_dist_lt v (half_pos hd)
  let i : Code := (a',b',d,m,n)
  have hm' : dist u i.l < (d:ℝ)/2 := hm
  have hn' : dist v i.r < (d:ℝ)/2 := hn
  have hdi : i.δ = (d:ℝ) := rfl
  refine ⟨i,⟨ha.trans ha'.le,hb'.le.trans hb,?_⟩,⟨⟨hax,hxb⟩,?_⟩,?_⟩
  · rw [hdi,← dist_eq_norm]
    rw [← dist_eq_norm] at hd'
    linarith only [hd,(lt_min_iff.mp hd').2,hm',hn',dist_triangle u i.l v,
      dist_triangle_right i.l v i.r]
  · filter_upwards [h₀.2] with z hz hy
    have H := hz ⟨ha'.trans hy.1,hy.2.trans hb'⟩
    rw [hdi,← dist_eq_norm,← dist_eq_norm]
    constructor
    · intro he
      exact (dist_triangle (f z) u i.l).trans ((add_le_add
        (show dist (f z) u ≤ (d:ℝ)/2 by rw [dist_eq_norm]; exact H.1 he) hm'.le).trans_eq
          (add_halves _))
    intro he
    exact (dist_triangle (f z) v i.r).trans ((add_le_add
      (show dist (f z) v ≤ (d:ℝ)/2 by rw [dist_eq_norm]; exact H.2 he) hn'.le).trans_eq
        (add_halves _))
  intro g y h' 
  refine ⟨h'.1,?_⟩
  filter_upwards [h'.2] with z hz hy
  have H := hz hy
  rw [hdi,← dist_eq_norm,← dist_eq_norm] at H
  rw [← dist_eq_norm,← dist_eq_norm]
  constructor
  · intro he
    linarith only [dist_triangle_right (g z) u i.l,H.1 he,hm',(lt_min_iff.mp hd').1,hd]
  intro he
  linarith only [dist_triangle_right (g z) v i.r,H.2 he,hn',(lt_min_iff.mp hd').1,hd]
end Code

def Tracks (L T : ℝ) (U : Path) (t x : ℝ) (u v : State) : Prop :=
  ∃ Y : ℝ → ℝ, Y t = x ∧ DifferentiableAt ℝ Y t ∧
    ∀ ε : ℝ, 0 < ε → ∃ a b, 0 ≤ a ∧ b ≤ L ∧ x ∈ Ioo a b ∧
      Recurrent {s | s ∈ Icc 0 T ∧ SplitAt L a b ε u v (U s) (Y s)} t

theorem tracks_ae (hU : TimeLip L T U) :
    ∀ᵐ t : ℝ, t ∈ Icc 0 T → ∀ x u v, u ≠ v → SpatialTrace L (U t) x u v →
      Tracks L T U t x u v := by
  obtain ⟨Y,hY,hm⟩ := Code.curves hU
  let A := fun ij : Code × Code =>
    {s | s ∈ Icc 0 T ∧ ij.2.reads L (U s) (Y ij.1 s)}
  have hd : ∀ᵐ t : ℝ, ∀ i, DifferentiableAt ℝ (Y i) t :=
    ae_all_iff.mpr fun i => (hY i).choose_spec.ae_differentiableAt
  filter_upwards [hd,recurrent_all A] with t hdt ht hT x u v hne h
  obtain ⟨i,hi,hi',_⟩ := Code.approximate h hne zero_lt_one
  have he := hm i hi t hT x hi'
  refine ⟨Y i,he,hdt i,?_⟩
  intro ε hε
  obtain ⟨j,hj,hj',hc⟩ := Code.approximate h hne hε
  have ha : t ∈ A (i,j) := ⟨hT,by change j.reads L (U t) (Y i t); rw [he]; exact hj'⟩
  refine ⟨j.a,j.b,hj.1,hj.2.1,hj'.1,?_⟩
  intro δ hδ
  filter_upwards [ht (i,j) ha δ hδ] with s hs
  obtain ⟨w,hw,hd⟩ := hs
  exact ⟨w,⟨hw.1,hc _ _ hw.2⟩,hd⟩

end Glass.JumpSign12
end


/-! The rescaled L¹ cost of a spatial step, including a small error in
the time of the selected profile and in the position of its split. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Glass.JumpSign12
open New12

variable {L T t x ε y z a b C r q s : ℝ} {u v : State} {f g : Profile} {U : Path}

def step (u v : State) (a : ℝ) : Profile := fun x => if x < a then u else v

theorem step_int (L a : ℝ) (u v : State) : Integrable (step u v a) (dx L) := by
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  exact Integrable.piecewise (s := Iio a) measurableSet_Iio.nullMeasurableSet
    (integrable_const u).integrableOn (integrable_const v).integrableOn

theorem step_dist (L a b : ℝ) (u v : State) :
    l1 L (step u v a) (step u v b) ≤ |a-b| * ‖u-v‖ := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have h := front_lip L 1 (a-b) b u v 0 h₀ 1 h₁
  unfold frontPath at h
  unfold step
  simpa only [mul_one,mul_zero,add_zero,show b+(a-b) = a by ring,sub_zero,abs_one] using h

theorem split_cost (h : SplitAt L a b ε u v g y) (hr : 0 < r)
    (ha : a ≤ x-r) (hb : x-r+2*r ≤ b) (ha' : 0 ≤ a) (hb' : b ≤ L)
    (hg : Integrable g (dx L)) :
    l1 (2*r) (fun w => g (x-r+w)) (fun w => step u v y (x-r+w)) ≤ 2*r*ε := by
  have hh := crop_integrable (ha'.trans ha) (hb.trans hb') hg
  have hi := crop_integrable (ha'.trans ha) (hb.trans hb') (step_int L y u v)
  have : IsFiniteMeasure (dx (2*r)) := by unfold dx; infer_instance
  have he : (∫ _w, ε ∂dx (2*r)) = 2*r*ε := by
    rw [dx,setIntegral_const,Real.volume_real_Ioo_of_le (by positivity),sub_zero,smul_eq_mul]
  rw [← he]
  refine integral_mono_ae (hh.sub hi).norm (integrable_const ε) ?_
  have hc := crop_ae (P := fun w => w ∈ Ioo a b →
      (w < y → ‖g w-u‖ ≤ ε) ∧ (y < w → ‖g w-v‖ ≤ ε))
    (ha'.trans ha) (hb.trans hb') h.2
  filter_upwards [hc,ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae
    (volume.ae_ne (y-(x-r)))] with w hw hw' hne
  have hj : x-r+w ∈ Ioo a b := ⟨by linarith only [hw'.1,ha],by linarith only [hw'.2,hb]⟩
  change ‖g (x-r+w) - step u v y (x-r+w)‖ ≤ ε
  unfold step
  split
  · exact (hw hj).1 (by assumption)
  exact (hw hj).2 (by grind)

theorem zoom_cost (hr : 0 < r) (ha : a ≤ x-r) (hb : x-r+2*r ≤ b)
    (ha' : 0 ≤ a) (hb' : b ≤ L) (hf : Integrable f (dx L)) (hg : Integrable g (dx L))
    (h : SplitAt L a b ε u v g y) (hfg : l1 L f g ≤ C*r) :
    l1 2 (fun w => f (x-r+w/r⁻¹)) (step u v z) ≤ C+2*ε + |(y-(x-r))/r-z| * ‖u-v‖ := by
  have hf' := crop_integrable (ha'.trans ha) (hb.trans hb') hf
  have hg' := crop_integrable (ha'.trans ha) (hb.trans hb') hg
  have hs := crop_integrable (ha'.trans ha) (hb.trans hb') (step_int L y u v)
  have hle := (l1_tri hf' hg' hs).trans
    (add_le_add ((crop_l1 (ha'.trans ha) (hb.trans hb') hf hg).trans hfg)
      (split_cost h hr ha hb ha' hb' hg))
  have he : r⁻¹*(2*r) = 2 := by field_simp
  have hscale := scale_l1 (L := 2*r) (inv_pos.mpr hr) (fun w => f (x-r+w))
    (fun w => step u v y (x-r+w))
  have hstep : (fun w => step u v y (x-r+w/r⁻¹)) = step u v ((y-(x-r))/r) := by
    funext w
    simp only [step,div_inv_eq_mul,lt_div_iff₀ hr,lt_sub_iff_add_lt']
  rw [he,hstep] at hscale
  have hi : Integrable (fun w => f (x-r+w/r⁻¹)) (dx 2) := by
    rw [← he]
    have hj : Integrable (fun w => f (x-r+w))
        (Measure.map (fun w : ℝ => w/r⁻¹) (dx (r⁻¹*(2*r)))) := by
      rw [scale_dx (inv_pos.mpr hr)]
      exact hf'.smul_measure ENNReal.ofReal_ne_top
    exact hj.comp_measurable (measurable_id.div_const _)
  refine (l1_tri hi (step_int 2 ((y-(x-r))/r) u v) (step_int 2 z u v)).trans
    (add_le_add ?_ (step_dist _ _ _ _ _))
  exact hscale.trans_le ((mul_le_mul_of_nonneg_left hle (inv_pos.mpr hr).le).trans_eq
    (by field_simp))

end Glass.JumpSign12
end


/-! For almost every time the local spatial jumps have actual
two-dimensional tangents, with convergence uniform in the rescaled
time slice. No conservation law is needed in this step. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Glass.JumpSign12
open New12

variable {L T t x ε y a b C r q s : ℝ} {u v : State} {U : Path}

theorem point_cost (hr : 0 < r) (he : 0 < ε) (he' : ε ≤ 1)
    (ha : a ≤ x-r) (hb : x-r+2*r ≤ b) (ha' : 0 ≤ a) (hb' : b ≤ L)
    (hC : 0 ≤ C) (hU : LipBound L T C U)
    (hi : ∀ t ∈ Icc 0 T, Integrable (U t) (dx L))
    (hq : q ∈ Icc (0:ℝ) 2) (h₀ : t-r+q/r⁻¹ ∈ Icc 0 T)
    {w : ℝ} (hw : w ∈ Icc 0 T) (h : SplitAt L a b ε u v (U w) y)
    (hd : |t-r+q/r⁻¹-w| ≤ ε * |t-r+q/r⁻¹-t|)
    (hy : |y-x-(w-t)*s| ≤ ε * |w-t|) :
    l1 2 (zoom U (t,x) r q) (frontPath s (1-s) u v q) ≤
      (C+2+(2+|s|)*‖u-v‖)*ε := by
  have hqt : |t-r+q/r⁻¹-t| ≤ r := by
    rw [div_inv_eq_mul,abs_le]
    constructor <;> nlinarith [hq.1,hq.2]
  have hm := hd.trans (mul_le_mul_of_nonneg_left hqt he.le)
  have hu : |w-t| ≤ 2*r := by
    have hl := hm.trans (mul_le_of_le_one_left hr.le he')
    exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp hl,abs_le.mp hqt])
  have hl : l1 L (U (t-r+q/r⁻¹)) (U w) ≤ (C*ε)*r := by
    rw [mul_assoc]
    exact (hU w hw _ h₀).trans (mul_le_mul_of_nonneg_left hm hC)
  have hz : |(y-(x-r))/r-(1-s+s*q)| ≤ (2+|s|)*ε := by
    have heq : (y-(x-r))/r-(1-s+s*q) = (y-(x-r)-(1-s+s*q)*r)/r := by
      field_simp
    rw [heq,abs_div,abs_of_pos hr,div_le_iff₀ hr]
    have he₀ := hy.trans (mul_le_mul_of_nonneg_left hu he.le)
    have he₁ := mul_le_mul_of_nonneg_right hm (abs_nonneg s)
    rw [← abs_mul,div_inv_eq_mul] at he₁
    exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp he₀,abs_le.mp he₁])
  exact (zoom_cost (z := 1-s+s*q) hr ha hb ha' hb' (hi _ h₀) (hi _ hw) h hl).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hz (norm_nonneg _))).trans_eq (by ring))

def SliceTangent (U : Path) (t x : ℝ) (u v : State) (s : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ q ∈ Icc (0:ℝ) 2,
    l1 2 (zoom U (t,x) r q) (frontPath s (1-s) u v q) ≤ δ

theorem Tracks.tangent (h : Tracks L T U t x u v) (ht : t ∈ Ioo 0 T)
    (hU : TimeLip L T U) : ∃ s, SliceTangent U t x u v s := by
  obtain ⟨Y,hx,hY,ha⟩ := h
  obtain ⟨hi,C,hC,hLip⟩ := hU
  let s := deriv Y t
  let K := C+2+(2+|s|)*‖u-v‖
  have hK : 0 < K := by unfold K; positivity
  refine ⟨s,?_⟩
  intro δ hδ
  let ε := min 1 (δ/K)
  have he : 0 < ε := lt_min zero_lt_one (div_pos hδ hK)
  obtain ⟨a,b,ha',hb',hx',hw⟩ := ha ε he
  obtain ⟨ρ,hρ,hρ'⟩ := Metric.eventually_nhds_iff.mp (hw ε he)
  obtain ⟨σ,hσ,hσ'⟩ := Metric.eventually_nhds_iff.mp (hY.hasDerivAt.isLittleO.def he)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hρ),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hσ)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hx'.1)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hx'.2)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.1),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr ht.2))]
    with r hr h₁ h₂ h₃ h₄ h₅ h₆ q hq
  change 0 < r at hr
  change r < σ/2 at h₂
  change r < x-a at h₃
  change r < b-x at h₄
  change r < t at h₅
  change r < T-t at h₆
  have hqt : |t-r+q/r⁻¹-t| ≤ r := by
    rw [div_inv_eq_mul,abs_le]
    constructor <;> nlinarith [hq.1,hq.2]
  have hm : dist (t-r+q/r⁻¹) t < ρ := by rw [Real.dist_eq]; exact hqt.trans_lt h₁
  obtain ⟨w,⟨hw',hw''⟩,hd⟩ := hρ' hm
  have hwt : dist w t < σ := by
    have hl := hd.trans (mul_le_of_le_one_left (abs_nonneg _) (min_le_left _ _))
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [abs_le.mp (hl.trans hqt),abs_le.mp hqt,h₂]
  have hd' := hσ' hwt
  simp only [Real.norm_eq_abs,smul_eq_mul,hx] at hd'
  have h₀ : t-r+q/r⁻¹ ∈ Icc 0 T := by
    constructor <;> linarith only [abs_le.mp hqt,h₅,h₆]
  refine (point_cost (s := s) hr he (min_le_left _ _) (by linarith only [h₃])
    (by linarith only [h₄]) ha' hb' hC hLip hi hq h₀ hw' hw'' hd hd').trans ?_
  change K*ε ≤ δ
  rw [mul_comm,← le_div_iff₀ hK]
  exact min_le_right _ _

theorem slice_tangents_ae (hU : TimeLip L T U) :
    ∀ᵐ t : ℝ, t ∈ Ioo 0 T → ∀ x u v, u ≠ v → SpatialTrace L (U t) x u v →
      ∃ s, SliceTangent U t x u v s := by
  filter_upwards [tracks_ae hU] with t h ht x u v hne htr
  exact (h (Ioo_subset_Icc_self ht) _ _ _ hne htr).tangent ht hU

end Glass.JumpSign12
end
