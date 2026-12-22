import Paper.Sections.Mesh
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! §6.2. A smooth interpolation of vector-valued middle-half means.
The moving unit average of smoothTransition at 2x has slope at most two. -/
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
noncomputable section
namespace Glass

private def stepPrimitive (x : ℝ) := ∫ t in (0:ℝ)..x, smoothTransition t

private theorem stepPrimitive_deriv (x : ℝ) :
    HasDerivAt stepPrimitive (smoothTransition x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (smoothTransition.continuous.intervalIntegrable 0 x)
    smoothTransition.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    smoothTransition.continuous.continuousAt

def meanStep (x : ℝ) := stepPrimitive (2*x) - stepPrimitive (2*x-1)

theorem meanStep_smooth : ContDiff ℝ ∞ meanStep := by
  have h : ContDiff ℝ ∞ stepPrimitive := by
    have he : deriv stepPrimitive = smoothTransition :=
      funext fun x => (stepPrimitive_deriv x).deriv
    exact contDiff_infty_iff_deriv.mpr
      ⟨fun x => (stepPrimitive_deriv x).differentiableAt, he.symm ▸ smoothTransition.contDiff⟩
  have hlin : ContDiff ℝ ∞ (fun x : ℝ => 2*x) := contDiff_const.mul contDiff_id
  exact (h.comp hlin).sub (h.comp (hlin.sub contDiff_const))

private theorem meanStep_integral (x : ℝ) :
    meanStep x = ∫ t in (2*x-1)..(2*x), smoothTransition t :=
  intervalIntegral.integral_interval_sub_left
    (smoothTransition.continuous.intervalIntegrable 0 (2*x))
    (smoothTransition.continuous.intervalIntegrable 0 (2*x-1))

theorem meanStep_left {x : ℝ} (hx : x ≤ 0) : meanStep x = 0 := by
  have he : EqOn smoothTransition (fun _ => 0) (uIcc (2*x-1) (2*x)) := by
    rw [uIcc_of_le (by linarith)]
    exact fun _ ht => smoothTransition.zero_of_nonpos (ht.2.trans (by linarith))
  rw [meanStep_integral, intervalIntegral.integral_congr he]
  simp

theorem meanStep_right {x : ℝ} (hx : 1 ≤ x) : meanStep x = 1 := by
  have he : EqOn smoothTransition (fun _ => 1) (uIcc (2*x-1) (2*x)) := by
    rw [uIcc_of_le (by linarith)]
    exact fun _ ht => smoothTransition.one_of_one_le ((show 1 ≤ 2*x-1 by linarith).trans ht.1)
  rw [meanStep_integral, intervalIntegral.integral_congr he, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

theorem meanStep_deriv (x : ℝ) :
    deriv meanStep x = smoothTransition (2*x) * 2 - smoothTransition (2*x-1) * 2 := by
  have h : HasDerivAt (fun y : ℝ => 2*y) 2 x := hasDerivAt_const_mul 2
  exact (((stepPrimitive_deriv (2*x)).comp x h).sub
    ((stepPrimitive_deriv (2*x-1)).comp x (h.sub_const 1))).deriv

theorem meanStep_bound (x : ℝ) : deriv meanStep x ∈ Icc (0:ℝ) 2 := by
  rw [meanStep_deriv]
  have h := smoothTransition.monotone (show 2*x-1 ≤ 2*x by linarith)
  constructor <;> linarith [smoothTransition.nonneg (2*x-1),smoothTransition.le_one (2*x)]

theorem meanStep_mono : Monotone meanStep :=
  monotone_of_deriv_nonneg (meanStep_smooth.differentiable (by simp)) (fun x => (meanStep_bound x).1)

theorem meanStep_range (x : ℝ) : meanStep x ∈ Icc (0:ℝ) 1 := by
  constructor
  · rcases le_total x 0 with h | h
    · exact (meanStep_left h).ge
    · exact (meanStep_left le_rfl).symm.trans_le (meanStep_mono h)
  · rcases le_total 1 x with h | h
    · exact (meanStep_right h).le
    · exact (meanStep_mono h).trans_eq (meanStep_right le_rfl)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

def gapParam (i : Fin n) (x : ℝ) := 2*((n+1:ℝ)*x - (i.val:ℝ) - 3/4)

def middleInterp (u : Fin (n+1) → E) (x : ℝ) : E :=
  u 0 + ∑ i : Fin n, meanStep (gapParam i x) • meanJumps u i

theorem middleInterp_smooth (u : Fin (n+1) → E) : ContDiff ℝ ∞ (middleInterp u) := by
  refine contDiff_const.add (ContDiff.sum (fun i _ => ?_))
  exact (meanStep_smooth.comp (show ContDiff ℝ ∞ (gapParam i) by unfold gapParam; fun_prop)).smul
    contDiff_const

omit [NormedSpace ℝ E] in
private theorem jump_prefix (u : Fin (n+1) → E) (j : Fin (n+1)) :
    u 0 + (∑ i : Fin n, if i.val < j.val then meanJumps u i else 0) = u j := by
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    have h : (∑ i : Fin n, if i.val < j.succ.val then meanJumps u i else 0) -
        (∑ i : Fin n, if i.val < j.castSucc.val then meanJumps u i else 0) = meanJumps u j := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        have hm : i.val < j.succ.val ↔ i.val < j.castSucc.val := by
          change i.val < j.val + 1 ↔ i.val < j.val
          omega
        simp only [hm,sub_self]
      · simp
    rw [sub_eq_iff_eq_add.mp h, add_comm (meanJumps u j), ← add_assoc, ih, meanJumps,
      add_sub_cancel]

private theorem middleInterp_eq (u : Fin (n+1) → E) (j : Fin (n+1)) {x : ℝ}
    (hl : ∀ i : Fin n, i.val < j.val → 1 ≤ gapParam i x)
    (hr : ∀ i : Fin n, j.val ≤ i.val → gapParam i x ≤ 0) :
    middleInterp u x = u j := by
  refine Eq.trans ?_ (jump_prefix u j)
  unfold middleInterp
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases lt_or_ge i.val j.val with hi | hi
  · rw [meanStep_right (hl i hi),one_smul,ite_eq_left hi]
  · rw [meanStep_left (hr i hi),zero_smul,ite_eq_right (not_lt.mpr hi)]

theorem middleInterp_middle (u : Fin (n+1) → E) (j : Fin (n+1)) {x : ℝ}
    (hx : x ∈ Icc (((j.val:ℝ)+1/4)/(n+1:ℝ)) (((j.val:ℝ)+3/4)/(n+1:ℝ))) :
    middleInterp u x = u j := by
  have hn : 0 < (n+1:ℝ) := by positivity
  apply middleInterp_eq
  · intro i hi
    have h : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hi
    unfold gapParam
    linarith [(div_le_iff₀ hn).mp hx.1]
  · intro i hi
    unfold gapParam
    linarith [(le_div_iff₀ hn).mp hx.2,Nat.cast_le (α := ℝ) |>.mpr hi]

theorem middleInterp_left (u : Fin (n+1) → E) {x : ℝ}
    (hx : x ≤ (3/4)/(n+1:ℝ)) : middleInterp u x = u 0 := by
  refine middleInterp_eq u 0 (fun i hi => by simp at hi) ?_
  intro i _
  unfold gapParam
  linarith [(le_div_iff₀ (show 0 < (n+1:ℝ) by positivity)).mp hx,Nat.cast_nonneg (α := ℝ) i.val]

theorem middleInterp_right (u : Fin (n+1) → E) {x : ℝ}
    (hx : ((n:ℝ)+1/4)/(n+1:ℝ) ≤ x) : middleInterp u x = u (Fin.last n) := by
  refine middleInterp_eq u (Fin.last n) ?_ (fun i hi => (not_le.mpr i.isLt hi).elim)
  intro i _
  have h : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  unfold gapParam
  linarith [(div_le_iff₀ (show 0 < (n+1:ℝ) by positivity)).mp hx]

private theorem middleInterp_local (u : Fin (n+1) → E) (i : Fin n) {x : ℝ}
    (hl : (i.val:ℝ)+1/4 ≤ (n+1:ℝ)*x) (hr : (n+1:ℝ)*x ≤ (i.val:ℝ)+7/4) :
    middleInterp u x = u i.castSucc + meanStep (gapParam i x) • meanJumps u i := by
  have h : (∑ j, meanStep (gapParam j x) • meanJumps u j) -
      (∑ j : Fin n, if j.val < i.castSucc.val then meanJumps u j else 0) =
        meanStep (gapParam i x) • meanJumps u i := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [Fin.val_castSucc]
      rcases lt_or_gt_of_ne hj with hji | hji
      · have he : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val < i.val from hji)
        have h' : 1 ≤ gapParam j x := by unfold gapParam; linarith
        rw [meanStep_right h',one_smul,ite_eq_left (show j.val < i.val from hji),sub_self]
      · have he : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val < j.val from hji)
        have h' : gapParam j x ≤ 0 := by unfold gapParam; linarith
        rw [meanStep_left h',zero_smul,ite_eq_right
          (not_lt.mpr (show i.val < j.val from hji).le),sub_self]
    · simp
  rw [middleInterp, sub_eq_iff_eq_add.mp h,add_comm (meanStep _ • _),← add_assoc,jump_prefix]

theorem middleInterp_gap (u : Fin (n+1) → E) (i : Fin n) {x : ℝ}
    (hx : x ∈ Icc (((i.val:ℝ)+3/4)/(n+1:ℝ)) (((i.val:ℝ)+5/4)/(n+1:ℝ))) :
    middleInterp u x = u i.castSucc + meanStep (gapParam i x) • meanJumps u i ∧
    ‖deriv (middleInterp u) x‖ ≤ 4*(n+1:ℝ)*‖meanJumps u i‖ := by
  have hn : 0 < (n+1:ℝ) := by positivity
  have hl : (i.val:ℝ)+1/4 < (n+1:ℝ)*x := by linarith [(div_le_iff₀ hn).mp hx.1]
  have hr : (n+1:ℝ)*x < (i.val:ℝ)+7/4 := by linarith [(le_div_iff₀ hn).mp hx.2]
  refine ⟨middleInterp_local u i hl.le hr.le,?_⟩
  have he : middleInterp u =ᶠ[𝓝 x]
      fun t => u i.castSucc + meanStep (gapParam i t) • meanJumps u i := by
    have hc : ContinuousAt (fun t => (n+1:ℝ)*t) x := by fun_prop
    filter_upwards [hc.eventually (Ioo_mem_nhds hl hr)] with t ht
    exact middleInterp_local u i ht.1.le ht.2.le
  have hp : HasDerivAt (gapParam i) (2*(n+1:ℝ)) x :=
    (((hasDerivAt_const_mul (n+1:ℝ)).sub_const (i.val:ℝ)).sub_const (3/4)).const_mul 2
  have hd := (((meanStep_smooth.differentiable (by simp) (gapParam i x)).hasDerivAt.comp x hp
    ).smul_const (meanJumps u i)).const_add (u i.castSucc)
  simp only [Function.comp_apply] at hd
  rw [he.deriv_eq,hd.deriv,norm_smul,Real.norm_of_nonneg
    (mul_nonneg (meanStep_bound _).1 (by positivity))]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right (meanStep_bound _).2 (by positivity : 0 ≤ 2*(n+1:ℝ))).trans_eq
    (by ring)

theorem middleInterp_mesh {k : ℕ} {c b x s : ℝ} (hk : 0 < k) (hc : 0 < c) (hb : 0 < b)
    (u : Fin (n+1) → E) (i : Fin n)
    (hx : x ∈ Icc (((i.val:ℝ)+3/4)/(n+1:ℝ)) (((i.val:ℝ)+5/4)/(n+1:ℝ)))
    (hs : ∀ r : Fin (10*(n+1)*k), x ∈ meshCell n k r.val →
      meshCell n k r.val ⊆ Ioo (0:ℝ) 1 →
        meshWeights k c b (meanJumps u) r / meshWidth n k ≤ -s) :
    ‖deriv (middleInterp u) x‖ ≤ -2*c*b*s :=
  mesh_slope hk hc hb i hx hs (middleInterp_gap u i hx).2

theorem middleInterp_flat (u : Fin (n+1) → E) {x : ℝ}
    (hx : ∀ i : Fin n, x ∉ Icc (((i.val:ℝ)+3/4)/(n+1:ℝ)) (((i.val:ℝ)+5/4)/(n+1:ℝ))) :
    deriv (middleInterp u) x = 0 := by
  have hn : 0 < (n+1:ℝ) := by positivity
  have hz (i : Fin n) : deriv meanStep (gapParam i x) = 0 := by
    rw [meanStep_deriv]
    have hi := hx i
    rw [mem_Icc, div_le_iff₀ hn, le_div_iff₀ hn] at hi
    by_cases h : gapParam i x ≤ 0
    · rw [smoothTransition.zero_of_nonpos (show 2 * gapParam i x ≤ 0 by linarith),
        smoothTransition.zero_of_nonpos (show 2 * gapParam i x - 1 ≤ 0 by linarith), sub_self]
    have h' : 1 ≤ gapParam i x := by
      unfold gapParam at *
      by_contra! h'
      exact hi ⟨by linarith, by linarith⟩
    rw [smoothTransition.one_of_one_le (show 1 ≤ 2 * gapParam i x by linarith),
      smoothTransition.one_of_one_le (show 1 ≤ 2 * gapParam i x - 1 by linarith), sub_self]
  have hd (i : Fin n) :
      HasDerivAt (fun y => meanStep (gapParam i y) • meanJumps u i) (0:E) x := by
    have hp : HasDerivAt (gapParam i) (2*(n+1:ℝ)) x :=
      (((hasDerivAt_const_mul (n+1:ℝ)).sub_const (i.val:ℝ)).sub_const (3/4)).const_mul 2
    simpa only [Function.comp_apply,hz,zero_mul,zero_smul] using
      (((meanStep_smooth.differentiable (by simp) (gapParam i x)).hasDerivAt.comp x hp).smul_const
        (meanJumps u i))
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)
  unfold middleInterp
  simpa only [Finset.sum_const_zero] using (hsum.const_add (u 0)).deriv

/-- The differential bound along the whole line under the nonincrease and
cellwise lower bounds of (6.2), also for a constant shift of the entropy. -/
theorem middleInterp_entropy {k : ℕ} {c b : ℝ} (hk : 0 < k) (hc : 0 < c) (hb : 0 < b)
    (u : Fin (n+1) → E) {S : ℝ → ℝ} (hm : Antitone S)
    (hs : ∀ r : Fin (10*(n+1)*k), meshCell n k r.val ⊆ Ioo (0:ℝ) 1 →
      ∀ x ∈ meshCell n k r.val, meshWeights k c b (meanJumps u) r / meshWidth n k ≤ -deriv S x)
    (a x : ℝ) : ‖deriv (middleInterp u) x‖ ≤ -2*c*b*deriv (fun t => S t + a) x := by
  rw [deriv_add_const]
  by_cases h : ∃ i : Fin n, x ∈ Icc (((i.val:ℝ)+3/4)/(n+1:ℝ)) (((i.val:ℝ)+5/4)/(n+1:ℝ))
  · obtain ⟨i,hi⟩ := h
    exact middleInterp_mesh hk hc hb u i hi (fun r hr hsub => hs r hsub x hr)
  · rw [middleInterp_flat u (not_exists.mp h), norm_zero]
    exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith [mul_pos hc hb]) hm.deriv_nonpos

theorem middleInterp_error (u : Fin (n+1) → E) (i : Fin n) {x : ℝ}
    (hx : x ∈ Icc (((i.val:ℝ)+3/4)/(n+1:ℝ)) (((i.val:ℝ)+5/4)/(n+1:ℝ))) :
    ‖middleInterp u x - u i.castSucc‖ ≤ ‖meanJumps u i‖ ∧
      ‖middleInterp u x - u i.succ‖ ≤ ‖meanJumps u i‖ := by
  let a := meanStep (gapParam i x)
  have ha : a ∈ Icc (0:ℝ) 1 := meanStep_range _
  have he : middleInterp u x = u i.castSucc + a • meanJumps u i := (middleInterp_gap u i hx).1
  constructor
  · rw [he, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ha.2
  · have hr : middleInterp u x - u i.succ = (a-1) • meanJumps u i := by
      rw [he, sub_smul, one_smul, meanJumps]
      abel
    rw [hr,norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr ha.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ha.1])

end Glass
