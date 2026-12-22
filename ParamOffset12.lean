import RecordOffset12
import JointClear12
import LaunchScale12
import ParamPlay12

/-! Joint continuity is requested for the six-unit physical solutions.
The markers and the complete gain records are constructed below.
The offsets are proposed parameters, not selected fixed points. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Glass.TrainMesh12
open New12 Initial12 Interaction12 Evolution12 Walk12 Walk12.Chain Launch12

variable {A : Type*} [TopologicalSpace A] {γ ε D C B L R Z J c b : ℝ} {K : Set Point}
  {n : ℕ} {w : Fin n → ℝ} {z : ↥(offsets n)} {f : Profile}

structure OffsetLeg (γ ε D C B L R Z J c b : ℝ) (K : Set Point)
    {n : ℕ} (w : Fin n → ℝ) (z : ↥(offsets n)) (f : Profile) where
  data : TrainData n c b
  weights : data.w = w
  positions : data.z = z.val
  U : Path
  W : Path
  Y : ℝ → ℝ
  leg : Relay12.Leg γ Z data f (fun x => U 6 (x+3)) U
  admissible : Admissible γ 6 8 W
  integrable : TimeContinuous 6 8 W
  same : ∀ t ∈ Icc (0:ℝ) 8, SliceEq 4 (U t) (W t)
  start : Y 0 = 0
  motion : MainMotion γ b (R*√c*b) Y
  clear : ∀ t ∈ Icc (0:ℝ) 2, Clear γ b (J*c*b) ((D+4)*(R*√c*b)) (Y t+3) (W t)
  sequence : ∃ (F : ℕ → Path) (X : ℕ → ℝ → ℝ) (k : ℕ → ℕ),
    StrictMono k ∧
    (∀ m, Nonempty (Passage data K γ ((R*√c*b)*mesh m) ε C L
       (B*initialSize (reference γ) f) (mesh m/2) (R*√c*b) m (F m) (X m))) ∧
    TendstoUniformlyOn (fun j t => X (k j) t-3) Y atTop (Icc (0:ℝ) 2) ∧
    (∀ ζ : ℝ, 0 < ζ → ∀ᶠ j in atTop, ∀ t ∈ Icc 0 8, l1 6 (F (k j) t) (W t) < ζ)

theorem OffsetLeg.range (p : OffsetLeg γ ε D C B L R Z J c b K w z f)
    (hg : 1 < γ) (hk : IsCompact K) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 2) :
    ∀ᵐ y ∂dx 6, p.W t y ∈ insert (reference γ) (rowGas γ '' K) := by
  obtain ⟨F,X,k,hk',hpass,hx,hlim⟩ := p.sequence
  let S := insert (reference γ) (rowGas γ '' K)
  have hS : IsCompact S := (hk.image (rowGas_smooth γ).continuous).insert _
  let a m := Classical.choice (hpass m)
  have hrow (m : ℕ) : ∀ y, F m t y ∈ S := by
    obtain ⟨j,hj,hu,_,_⟩ := (a m).slab t ht
    exact ((a m).range hj hu).2
  have ht' : t ∈ Icc (0:ℝ) 8 := ⟨ht.1,ht.2.trans (by norm_num)⟩
  have hi (m : ℕ) : Integrable (F m t) (dx 6) := by
    obtain ⟨M,A,hE⟩ := (a m).evolves
    obtain ⟨_,_,est⟩ := anchored_estimates hg hk
    exact ((est (by norm_num) (by norm_num) le_rfl (hE.trial 6)).1.2 t ht').1
  have hl : Tendsto (fun j => l1 6 (F (k j) t) (p.W t)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    filter_upwards [hlim e he] with j hj
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (l1_nonneg _ _ _)]
    exact hj t ht'
  obtain ⟨σ,hσ,hconv⟩ := trace_subsequence (fun j => hi (k j)) (p.integrable t ht').1 hl
  filter_upwards [hconv] with x hx
  exact hS.isClosed.mem_of_tendsto hx (Eventually.of_forall fun j => hrow (k (σ j)) x)

theorem OffsetLeg.end_l1 {w' : Fin n → ℝ} {z' : ↥(offsets n)} {f' : Profile}
    (p : OffsetLeg γ ε D C B L R Z J c b K w z f)
    (q : OffsetLeg γ ε D C B L R Z J c b K w' z' f') :
    l1 1 (fun y => p.U 6 (y+3)) (fun y => q.U 6 (y+3)) ≤ l1 6 (p.W 6) (q.W 6) := by
  have h6 : (6:ℝ) ∈ Icc 0 8 := by norm_num
  rw [l1_of_eq (New12.right_window_ae (P := fun x => p.U 6 x = p.W 6 x) (p.same 6 h6))
    (New12.right_window_ae (P := fun x => q.U 6 x = q.W 6 x) (q.same 6 h6))]
  let d (y : ℝ) := ‖p.W 6 y-q.W 6 y‖
  change (∫ y in Ioo (0:ℝ) 1, d (y+3)) ≤ ∫ y, d y ∂dx 6
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right d,intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo]
  have hi : Integrable d (dx 6) := ((p.integrable _ h6).1.sub (q.integrable _ h6).1).norm
  exact setIntegral_mono_set hi (ae_of_all _ fun _ => norm_nonneg _)
    (Eventually.of_forall (Ioo_subset_Ioo (by norm_num) (by norm_num)))

def UniformPath (W : A → Path) : Prop :=
  ∀ a (δ : ℝ), 0 < δ → ∀ᶠ z in 𝓝 a, ∀ t ∈ Icc (0:ℝ) 8,
    l1 6 (W a t) (W z t) ≤ δ

def JointLegs (A : Type*) [TopologicalSpace A] (γ ε D C B L R Z J c b : ℝ)
    (K : Set Point) (n : ℕ) : Prop :=
  ∀ (w : A → Fin n → ℝ) (z : A → ↥(offsets n)) (f : A → Profile),
    Continuous w → Continuous z → Relay12.ContinuousL1 f →
    (∀ a i, 0 ≤ w a i) → (∀ a, (∑ i, w a i) ≤ √c*b) →
    (∀ a, Near 1 (reference γ) (c*b) (f a)) →
    ∃ p : ∀ a, OffsetLeg γ ε D C B L R Z J c b K (w a) (z a) (f a),
      UniformPath (fun a => (p a).W)

theorem param_of_joint (H : Box γ D ε K) (hk : IsCompact K)
    (hC : 0 < C) (hB : 0 < B) (hL : 0 < L) (hR : 1 ≤ R) (hJ : 0 < J)
    (hscale : R = scale C D L B) :
    ∃ α c₀ : ℝ, 0 < α ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧
      ∀ {A : Type*} [TopologicalSpace A] {n : ℕ} {c b : ℝ},
      0 < n → 0 < b → b ≤ α → b ≤ c → c ≤ c₀ →
      JointLegs A γ ε D C B L R Z J c b K n →
      Relay12.ParamLaunch A γ Z (Passage.recordScale γ L B C R) c b n := by
  have hg := H.gas
  have hD := H.lip.1
  obtain ⟨u,hu,go⟩ := launch_family hg
  obtain ⟨v,hv,closing⟩ := closing_band hg hD
  obtain ⟨a,ha,hbudget⟩ := Passage.marking_scales H hB hC hL
  obtain ⟨c₀,hc₀,hc₀',hsmall⟩ := launch_scales hD (zero_lt_one.trans_le hR) hJ
  refine ⟨min u (min v a),c₀,by positivity,hc₀,hc₀'.trans (by norm_num),?_⟩
  intro A inst n c b hn hb hb' hbc hc hjoint w z f hw hz hf hw₀ hsum hnear
  obtain ⟨p,hcont⟩ := hjoint w z f hw hz hf hw₀ hsum hnear
  obtain ⟨hu',hv',ha'⟩ : b ≤ u ∧ b ≤ v ∧ b ≤ a := by simpa only [le_min_iff] using hb'
  have hc' : c ≤ 1 := hc.trans (hc₀'.trans (by norm_num))
  have hb₀ := hbc.trans (hc.trans hc₀')
  let r := R*√c*b
  obtain ⟨_,hband,hbehind,hgap,hwidth⟩ := hsmall hb hbc hc
  obtain ⟨hM,hOther,hε,hBound,hVisits⟩ := hbudget hb ha' hc'
  have hcr : 0 ≤ c := hb.le.trans hbc
  have hsqrt : c ≤ √c := by nlinarith only [sq_sqrt hcr,sqrt_nonneg c,sqrt_le_one.mpr hc']
  have hrb : b^2 ≤ r := by
    unfold r
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hbc.trans (hsqrt.trans (le_mul_of_one_le_left (sqrt_nonneg c) hR))) hb.le
  have hclose := closing hb hv' hrb hbehind
  let S := insert (reference γ) (rowGas γ '' K)
  have hS : IsCompact S := (hk.image (rowGas_smooth γ).continuous).insert _
  have hp : S ⊆ {z | Physical γ z} := by
    rintro z (rfl|⟨q,_,rfl⟩)
    · exact physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
    exact gasState_physical hg _ _ _
  obtain ⟨Bsound,W,he,hD'⟩ := launch_data hg hS hp (fun a => (p a).integrable)
    (fun a => (p a).range hg hk) (fun a => (p a).clear) (fun a => (p a).motion)
    (fun a => (p a).start) hgap hband (hwidth n) hbehind (by
      intro a δ hδ
      filter_upwards [hcont a δ hδ] with e he
      exact fun t ht => he t ⟨ht.1,ht.2.trans (by norm_num)⟩)
  obtain ⟨s,M,_,_,hmove,hmarks⟩ := go hb hu' hD'
  have hm (a : A) : (fun i => -M a i 0) ∈ offsets n :=
    ⟨⟨fun i => ((hmarks a).2.2.2 i).2.2.2.2.1.1.le,
      fun i => ((hmarks a).2.2.2 i).2.2.2.2.1.2.le.trans (by norm_num)⟩,
      (hmarks a).2.1.monotone⟩
  refine ⟨fun a => (p a).data,fun a => (p a).U,fun a => ⟨_,hm a⟩,hmove.subtype_mk hm,?_,?_⟩
  · intro a δ hδ
    filter_upwards [hcont a δ hδ] with e he
    exact ((p a).end_l1 (p e)).trans (he 6 (by norm_num))
  intro a
  refine ⟨(p a).weights,(p a).positions,(p a).leg,?_⟩
  intro hfix
  obtain ⟨F,X,k,hk',hpass,hx,hlim⟩ := (p a).sequence
  exact record_at_offset H hk hB hC hL hb hb₀ hbc hc' hn hscale (hnear a) hM hOther
    hε hBound hVisits hclose (p a).admissible (p a).integrable (p a).same (p a).leg.data
    (p a).motion (p a).start (he a) (thaw (hmarks a))
    (fun i => (congrFun (p a).positions i).trans (congrFun (congrArg Subtype.val hfix) i).symm)
    (hD'.bound a) hk' hpass hx hlim

/-- Existence of each certificate requires no selection theorem. -/
theorem offset_exists (H : Box γ D ε K) (hk : IsCompact K) :
    ∃ α C B L R Z J : ℝ, 0 < α ∧ 0 < C ∧ 0 < B ∧ 0 < L ∧ 1 ≤ R ∧ 0 < Z ∧
    0 < J ∧ R = scale C D L B ∧
    ∀ {n : ℕ} {c b : ℝ} (w : Fin n → ℝ) (z : ↥(offsets n)) (f : Profile),
      0 < b → b ≤ α → b ≤ c → c ≤ 1 → (D+4)*R*√c ≤ 1/256 →
      Near 1 (reference γ) (c*b) f → (∀ i, 0 ≤ w i) → (∑ i,w i ≤ √c*b) →
      Nonempty (OffsetLeg γ ε D C B L R Z J c b K w z f) := by
  obtain ⟨α,C,B,L,R,Z,J,hα,hC,hB,hL,hR,hZ,hJ,hr,go⟩ := joint_clear H hk
  refine ⟨α,C,B,L,R,Z,J,hα,hC,hB,hL,hR,hZ,hJ,hr,?_⟩
  intro n c b w z f hb hb' hbc hc hs hf hw hsum
  let d : TrainData n c b := ⟨w,z.val,hw,hsum,z.property.2,
    fun i => ⟨z.property.1.1 i,z.property.1.2 i⟩⟩
  obtain ⟨U,W,Y,F,X,k,hU,hT,hinit,hbd,hW,⟨β,hβ⟩,he,hy,hm,hk',hp,hx,hlim,hclear⟩ :=
    go d hb hb' hbc hc hs hf
  exact ⟨⟨d,rfl,rfl,U,W,Y,⟨hU,hT,hinit,hbd,rfl⟩,hW,hβ.1,he,hy,hm,hclear,
    F,X,k,hk',hp,hx,hlim⟩⟩

/-- A continuity estimate on the six-unit solutions is sufficient.
No continuity at a previously selected fixed point is used. -/
def OffsetContinuous (A : Type*) [TopologicalSpace A] (γ ε D C B L R Z J c b : ℝ)
    (K : Set Point) (n : ℕ) : Prop :=
  ∀ (w : A → Fin n → ℝ) (z : A → ↥(offsets n)) (f : A → Profile),
    Continuous w → Continuous z → Relay12.ContinuousL1 f →
    (∀ a i, 0 ≤ w a i) → (∀ a, (∑ i, w a i) ≤ √c*b) →
    (∀ a, Near 1 (reference γ) (c*b) (f a)) →
    ∀ p : ∀ a, OffsetLeg γ ε D C B L R Z J c b K (w a) (z a) (f a),
      UniformPath (fun a => (p a).W)

theorem param_of_continuity (H : Box γ D ε K) (hk : IsCompact K) :
    ∃ α C B L R Z J : ℝ, 0 < α ∧ 0 < C ∧ 0 < B ∧ 0 < L ∧ 1 ≤ R ∧ 0 < Z ∧
      0 < J ∧ R = scale C D L B ∧
      ∀ {A : Type*} [TopologicalSpace A] {n : ℕ} {c b : ℝ},
      0 < n → 0 < b → b ≤ c → c ≤ α →
      OffsetContinuous A γ ε D C B L R Z J c b K n →
      Relay12.ParamLaunch A γ Z (Passage.recordScale γ L B C R) c b n := by
  obtain ⟨α,C,B,L,R,Z,J,hα,hC,hB,hL,hR,hZ,hJ,hr,go⟩ := offset_exists H hk
  obtain ⟨β,δ,hβ,hδ,hδ',g⟩ := param_of_joint (Z := Z) H hk hC hB hL hR hJ hr
  obtain ⟨s,hs,_,hsmall⟩ := launch_scales H.lip.1 (zero_lt_one.trans_le hR) hJ
  refine ⟨min α (min β (min δ s)),C,B,L,R,Z,J,by positivity,hC,hB,hL,hR,hZ,hJ,hr,?_⟩
  intro A inst n c b hn hb hbc hc hcont
  simp only [le_min_iff] at hc
  apply g hn hb (hbc.trans hc.2.1) hbc hc.2.2.1
  intro w z f hw hz hf hw₀ hsum hnear
  let p a := Classical.choice (go (w a) (z a) (f a) hb (hbc.trans hc.1) hbc
    (hc.2.2.1.trans hδ') (hsmall hb hbc hc.2.2.2).1 (hnear a) (hw₀ a) (hsum a))
  exact ⟨p,hcont w z f hw hz hf hw₀ hsum hnear p⟩

end Glass.TrainMesh12

