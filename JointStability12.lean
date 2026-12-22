import ParamOffset12
import TrainFamily12
import OffsetCont12

/-! Initial-data dependence when strengths, offsets, and the background
all vary. No continuity of the front-tracking representatives is used. -/
noncomputable section
open Set Real Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal
namespace Glass.TrainMesh12
open New12 Initial12 Interaction12 Evolution12 Walk12 Walk12.Chain Launch12
variable {A : Type*} [TopologicalSpace A] {γ ε D C B L R Z J c b : ℝ} {K : Set Point}
  {n : ℕ} {w : Fin n → ℝ} {z : ↥(offsets n)} {f : Profile}

theorem OffsetLeg.initial_full (p : OffsetLeg γ ε D C B L R Z J c b K w z f)
    (hg : 1 < γ) (hk : IsCompact K) :
    SliceEq 6 (p.W 0) (fun x => New12.train γ b w z.val f (x-3)) := by
  have h0 : (0:ℝ) ∈ Icc 0 8 := by norm_num
  have hleft : SliceEq 4 (p.W 0) (fun x => New12.train γ b w z.val f (x-3)) := by
    have h := (p.same 0 h0).symm.trans (p.leg).data
    rw [p.weights,p.positions] at h
    exact h
  obtain ⟨F,X,k,hk',hpass,hx,hlim⟩ := p.sequence
  have hi (j : ℕ) : Integrable (F (k j) 0) (dx 6) := by
    obtain ⟨M,B,hE⟩ := (Classical.choice (hpass (k j))).evolves
    obtain ⟨_,_,est⟩ := anchored_estimates hg hk
    exact ((est (by norm_num) (by norm_num) le_rfl (hE.trial 6)).1.2 0 h0).1
  have hl : Tendsto (fun j => l1 6 (F (k j) 0) (p.W 0)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    filter_upwards [hlim e he] with j hj
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (l1_nonneg _ _ _)]
    exact hj 0 h0
  obtain ⟨σ,_,hconv⟩ := trace_subsequence hi (p.integrable 0 h0).1 hl
  have hleft' : ∀ᵐ x ∂volume, x ∈ Ioo (0:ℝ) 4 → p.W 0 x = New12.train γ b w z.val f (x-3) :=
    (ae_restrict_iff' measurableSet_Ioo).mp hleft
  filter_upwards [ae_restrict_of_ae hleft',hconv,ae_restrict_mem measurableSet_Ioo] with x he ht hx
  by_cases hh : x < 4
  · exact he ⟨hx.1,hh⟩
  have htail : ∀ j, F (k (σ j)) 0 x = reference γ := fun j =>
    (Classical.choice (hpass (k (σ j)))).initial_tail x (le_of_not_gt hh)
  have hconst : Tendsto (fun j => F (k (σ j)) 0 x) atTop (𝓝 (reference γ)) := by
    simpa only [htail] using (tendsto_const_nhds (x := reference γ) (f := (atTop : Filter ℕ)))
  have eq := tendsto_nhds_unique ht hconst
  rw [eq,New12.train,ite_eq_right,ite_eq_right]
  · exact fun hx => hh (by linarith only [hx.2])
  exact fun hx => hh (by linarith only [hx.2])

private theorem translated_mass {g : Profile}
    (hf : Integrable f (dx 1)) (hg : Integrable g (dx 1)) :
    let v := (Ioo (3:ℝ) 4).indicator (fun x => ‖f (x-3)-g (x-3)‖)
    Integrable v ∧ (∫ x, v x) = l1 1 f g := by
  intro v
  let q (x : ℝ) := ‖f x-g x‖
  have hi : IntervalIntegrable q volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (hf.sub hg).norm
  have hi' : IntervalIntegrable (fun x => q (x-3)) volume 3 4 := by
    convert hi.comp_sub_right 3 using 1 <;> norm_num
  constructor
  · exact (integrable_indicator_iff measurableSet_Ioo).mpr
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (3:ℝ) ≤ 4)).mp hi')
  change (∫ x, (Ioo (3:ℝ) 4).indicator (fun y => q (y-3)) x) = ∫ x in Ioo (0:ℝ) 1, q x
  rw [integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (3:ℝ) ≤ 4),
    intervalIntegral.integral_comp_sub_right q,sub_self,show (4:ℝ)-3 = 1 by norm_num,
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]

private theorem same_offsets (hg : 1 < γ) (hk : IsCompact K) (hb : 0 ≤ b)
    (hb' : b ≤ 1) (hc : c ≤ 1) {w' : Fin n → ℝ} {f' : Profile}
    (p : OffsetLeg γ ε D C B L R Z J c b K w z f)
    (q : OffsetLeg γ ε D C B L R Z J c b K w' z f')
    {T : ℝ≥0} (hT : LipschitzOnWith T (trainState γ) (Icc 0 2))
    (hf : Integrable f (dx 1)) (hf' : Integrable f' (dx 1)) :
    l1 6 (p.W 0) (q.W 0) ≤ 6*((T:ℝ)*∑ i, |w i-w' i|)+l1 1 f f' := by
  have : IsFiniteMeasure (dx 6) := by unfold dx; infer_instance
  let v := (Ioo (3:ℝ) 4).indicator (fun x => ‖f (x-3)-f' (x-3)‖)
  obtain ⟨hv,hv'⟩ := translated_mass hf hf'
  have hv₀ (x) : 0 ≤ v x := indicator_nonneg (fun _ _ => norm_nonneg _) _
  let M := (T:ℝ)*∑ i, |w i-w' i|
  have hM : 0 ≤ M := mul_nonneg T.coe_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hx {u : Fin n → ℝ} {g : Profile} (r : OffsetLeg γ ε D C B L R Z J c b K u z g)
      (x : ℝ) : trainQ b u z.val x ∈ Icc 0 2 := by
    have h := (train_profile r.data hb hc).2.1 x
    rw [r.weights,r.positions] at h
    exact ⟨hb.trans h.1,h.2.trans (by linarith)⟩
  have hi : Integrable (fun x => M + v x) (dx 6) :=
    (integrable_const M).add (hv.mono_measure Measure.restrict_le_self)
  have ht : (0:ℝ) ∈ Icc 0 8 := by norm_num
  refine (integral_mono_ae (((p.integrable 0 ht).1.sub (q.integrable 0 ht).1).norm) hi ?_).trans ?_
  · filter_upwards [p.initial_full hg hk,q.initial_full hg hk] with x h₁ h₂
    change ‖p.W 0 x-q.W 0 x‖ ≤ M + v x
    rw [h₁,h₂]
    by_cases h : x-3 ∈ Ioo (0:ℝ) 1
    · have h' : x ∈ Ioo (3:ℝ) 4 := ⟨by linarith [h.1],by linarith [h.2]⟩
      simpa only [New12.train,ite_eq_left h,v,indicator_of_mem h'] using
        (show ‖f (x-3)-f' (x-3)‖ ≤ M + ‖f (x-3)-f' (x-3)‖ from le_add_of_nonneg_left hM)
    rw [New12.train,New12.train,ite_eq_right h,ite_eq_right h]
    split
    · refine (hT.norm_sub_le (hx p _) (hx q _)).trans (le_trans ?_ (le_add_of_nonneg_right (hv₀ x)))
      unfold M
      refine mul_le_mul_of_nonneg_left ?_ T.coe_nonneg
      rw [Real.norm_eq_abs,trainQ,trainQ,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      split <;> simp
    simpa using add_nonneg hM (hv₀ x)
  · have hvol : (∫ _ : ℝ, M ∂dx 6) = 6*M := by
      rw [dx,setIntegral_const,Real.volume_real_Ioo_of_le (by norm_num),sub_zero,smul_eq_mul]
    have hv6 : Integrable v (dx 6) := hv.mono_measure Measure.restrict_le_self
    rw [integral_add (integrable_const _) hv6,hvol]
    exact add_le_add le_rfl ((setIntegral_le_integral hv (Eventually.of_forall hv₀)).trans_eq hv')

structure OffsetSolver (γ ε D C B L R Z J c b : ℝ) (K : Set Point) (n : ℕ) where
  solve : ∀ (w : Fin n → ℝ) (z : ↥(offsets n)) (f : Profile),
    (∀ i, 0 ≤ w i) → (∑ i,w i ≤ √c*b) → Near 1 (reference γ) (c*b) f →
      OffsetLeg γ ε D C B L R Z J c b K w z f

structure Start (γ c b : ℝ) (n : ℕ) where
  w : Fin n → ℝ
  z : ↥(offsets n)
  f : Profile
  nn : ∀ i, 0 ≤ w i
  mass : ∑ i,w i ≤ √c*b
  near : Near 1 (reference γ) (c*b) f

variable (s : OffsetSolver γ ε D C B L R Z J c b K n)

def OffsetSolver.W (a : Start γ c b n) : Path :=
  (s.solve a.w a.z a.f a.nn a.mass a.near).W

def OffsetSolver.Stable :=
  ∀ a : Start γ c b n, ∀ τ : ℝ, 0 < τ → ∃ δ : ℝ, 0 < δ ∧
    ∀ a' : Start γ c b n, l1 6 (s.W a 0) (s.W a' 0) ≤ δ →
      ∀ t ∈ Icc (0:ℝ) 8, l1 6 (s.W a t) (s.W a' t) ≤ τ

theorem OffsetSolver.initial_cost (hg : 1 < γ) (hk : IsCompact K) (hb : 0 ≤ b)
    (hb' : b ≤ 1) (hc : c ≤ 1) :
    ∃ T Q : ℝ, ∀ a d : Start γ c b n,
    l1 6 (s.W a 0) (s.W d 0) ≤ Q*b*‖a.z.val-d.z.val‖+
      (6*(T*∑ i,|a.w i-d.w i|)+l1 1 a.f d.f) := by
  have hd : ContDiff ℝ 1 (trainState γ) :=
    ((rowGas_smooth γ).comp
      (show ContDiff ℝ ∞ (fun q : ℝ => (q,q,entropy γ (reference γ))) by fun_prop)).of_le
      (by decide)
  obtain ⟨T,hT⟩ := hd.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := (0:ℝ)) (b := 2))
  obtain ⟨Q,_,hQ⟩ := train_offset_norm γ
  refine ⟨T,Q,?_⟩
  intro a d
  let p := s.solve a.w a.z a.f a.nn a.mass a.near
  let m := s.solve a.w d.z a.f a.nn a.mass a.near
  let q := s.solve d.w d.z d.f d.nn d.mass d.near
  have ht : (0:ℝ) ∈ Icc 0 8 := by norm_num
  refine (l1_tri (p.integrable 0 ht).1 (m.integrable 0 ht).1 (q.integrable 0 ht).1).trans
    (add_le_add ?_ (same_offsets hg hk hb hb' hc m q hT a.near.1 d.near.1))
  rw [l1_of_eq (p.initial_full hg hk) (m.initial_full hg hk)]
  exact hQ hb hb' a.nn (a.mass.trans (mul_le_of_le_one_left hb (sqrt_le_one.mpr hc)))

theorem OffsetSolver.joint (hg : 1 < γ) (hk : IsCompact K) (hb : 0 ≤ b)
    (hb' : b ≤ 1) (hc : c ≤ 1) (h : s.Stable) :
    JointLegs A γ ε D C B L R Z J c b K n := by
  intro w z f hw hz hf hw₀ hs hnear
  let u : A → Start γ c b n := fun a => ⟨w a,z a,f a,hw₀ a,hs a,hnear a⟩
  refine ⟨fun a => s.solve (w a) (z a) (f a) (hw₀ a) (hs a) (hnear a),?_⟩
  obtain ⟨T,Q,hcost⟩ := s.initial_cost hg hk hb hb' hc
  intro a τ hτ
  obtain ⟨δ,hδ,step⟩ := h (u a) τ hτ
  let p (d : A) := Q*b*‖(z a).val-(z d).val‖+6*(T*∑ i, |w a i-w d i|)
  have hp : Continuous p := by unfold p; fun_prop
  have hp₀ : p a < δ/2 := by simpa [p] using half_pos hδ
  filter_upwards [hp.continuousAt.eventually (gt_mem_nhds hp₀),hf a _ (half_pos hδ)] with d hd hd'
  apply step (u d)
  refine (hcost (u a) (u d)).trans ?_
  rw [← add_assoc]
  exact (add_le_add hd.le hd').trans_eq (add_halves δ)

end Glass.TrainMesh12
