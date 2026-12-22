import Paper.Sections.ReconstructionBound
import Paper.Sections.MixIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! §9.3. Compare the actual reconstruction with a frozen spatial orbit
starting from the same state at the left endpoint. -/
open Set MeasureTheory Real Filter
open scoped Matrix.Norms.Operator
namespace Glass
set_option backward.isDefEq.respectTransparency false
attribute [local instance] gasMatrixOpTopology

/-- The coefficient in Gronwall's inequality can be highly concentrated.
Only its integral enters the exponential. -/
theorem spatial_gronwall {a x d : ℝ} {f g : ℝ → ℝ} (hx : a ≤ x)
    (hf : Continuous f) (hg : Continuous g)
    (hn : ∀ t ∈ Icc a x, 0 ≤ g t)
    (hb : ∀ t ∈ Icc a x, f t ≤ d + ∫ y in a..t, f y * g y) :
    f x ≤ d * exp (∫ t in a..x, g t) := by
  let F := fun t => d + ∫ y in a..t, f y * g y
  let G := fun t => ∫ y in a..t, g y
  have hd (u : ℝ → ℝ) (hu : Continuous u) (t : ℝ) :
      HasDerivAt (fun r => ∫ y in a..r, u y) (u t) t :=
    intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable a t)
      hu.stronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt
  have hF (t) : HasDerivAt F (f t * g t) t := (hd _ (hf.mul hg) t).const_add d
  have hG (t) : HasDerivAt G (g t) t := hd _ hg t
  let H := fun t => F t * exp (-G t)
  have hH (t) : HasDerivAt H (f t * g t * exp (-G t) +
      F t * (exp (-G t) * -g t)) t :=
    (hF t).mul (hG t).neg.exp
  have hm : AntitoneOn H (Icc a x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a x)
    · exact fun t _ => (hH t).continuousAt.continuousWithinAt
    · exact fun t _ => (hH t).differentiableAt.differentiableWithinAt
    intro t ht
    rw [(hH t).deriv]
    have h : f t ≤ F t := hb t (interior_subset ht)
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (hn t (interior_subset ht))) (exp_pos (-G t)).le]
  have h := hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  have h0 : H a = d := by simp [H,F,G]
  rw [h0] at h
  change F x * exp (-G x) ≤ d at h
  rw [exp_neg,← div_eq_mul_inv] at h
  exact (hb x (right_mem_Icc.mpr hx)).trans ((div_le_iff₀ (exp_pos _)).mp h)

variable {a x B : ℝ} {Z W R A : ℝ → GasMatrix}

theorem spatial_comparison (hx : a ≤ x)
    (hR : Continuous R) (hA : Continuous A)
    (hz : ∀ y, HasDerivAt Z (Z y * R y) y)
    (hw : ∀ y, HasDerivAt W (W y * A y) y)
    (he : Z a = W a) (hb : ∀ y ∈ Icc a x, ‖W y‖ ≤ B) :
    ‖Z x - W x‖ ≤ B * exp (∫ t in a..x, ‖R t‖) * (∫ t in a..x, ‖R t - A t‖) := by
  have hB := (norm_nonneg _).trans (hb a (left_mem_Icc.mpr hx))
  have hZ : Continuous Z := continuous_iff_continuousAt.mpr fun y => (hz y).continuousAt
  have hW : Continuous W := continuous_iff_continuousAt.mpr fun y => (hw y).continuousAt
  let f := fun y => ‖Z y - W y‖
  let g := fun y => ‖R y‖
  let h := fun y => ‖R y - A y‖
  have hf : Continuous f := (hZ.sub hW).norm
  have hg : Continuous g := hR.norm
  have hh : Continuous h := (hR.sub hA).norm
  have hd : Continuous (fun y => Z y * R y - W y * A y) := (hZ.mul hR).sub (hW.mul hA)
  have hi (t) (ht : t ∈ Icc a x) : f t ≤ B * (∫ y in a..x, h y) + ∫ y in a..t, f y * g y := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => (hz y).sub (hw y)) (hd.intervalIntegrable a t)
    change (∫ y in a..t, Z y * R y - W y * A y) = Z t - W t - (Z a - W a) at h1
    rw [he,sub_self,sub_zero] at h1
    calc
      f t = ‖∫ y in a..t, Z y * R y - W y * A y‖ := congrArg norm h1.symm
      _ ≤ ∫ y in a..t, ‖Z y * R y - W y * A y‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ y in a..t, B * h y + f y * g y := by
        refine intervalIntegral.integral_mono_on ht.1 (hd.norm.intervalIntegrable a t)
          (((continuous_const.mul hh).add (hf.mul hg)).intervalIntegrable a t) ?_
        intro y hy
        rw [show Z y * R y - W y * A y = W y * (R y - A y) + (Z y - W y) * R y by
          rw [mul_sub, sub_mul]; abel]
        refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_) (norm_mul_le _ _))
        exact mul_le_mul_of_nonneg_right (hb y ⟨hy.1,hy.2.trans ht.2⟩) (norm_nonneg _)
      _ ≤ _ := by
        rw [intervalIntegral.integral_add (f := fun y => B * h y) (g := fun y => f y * g y)
          ((continuous_const.mul hh).intervalIntegrable a t)
          ((hf.mul hg).intervalIntegrable a t), intervalIntegral.integral_const_mul]
        exact add_le_add_left (mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
            (Eventually.of_forall fun _ => norm_nonneg _) (hh.intervalIntegrable a x)) hB) _
  exact (spatial_gronwall hx hf hg (fun _ _ => norm_nonneg _) hi).trans_eq
    (by unfold h g; ring)


variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K V : ℝ}

/-- Splitting the discrepancy into off-group density and on-group
generator error requires neither disjoint supports nor strict positivity. -/
theorem frozen_discrepancy (I : Finset ι) (q : ι → ℝ) (T : ι → GasMatrix)
    (G : GasMatrix) (hq : ∀ i, 0 ≤ q i) (hb : ∀ i, ‖T i‖ ≤ K) :
    ‖mixR q T - (∑ i ∈ I, q i) • G‖ ≤
      K * (∑ i ∈ Iᶜ, q i) + ∑ i ∈ I, q i * ‖T i - G‖ := by
  have h : mixR q T - (∑ i ∈ I, q i) • G =
      (∑ i ∈ Iᶜ, q i • T i) + ∑ i ∈ I, q i • (T i - G) := by
    unfold mixR
    rw [← Finset.sum_add_sum_compl I (fun i => q i • T i),Finset.sum_smul]
    simp only [smul_sub,Finset.sum_sub_distrib]
    abel
  rw [h,Finset.mul_sum]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_)
    ((norm_sum_le _ _).trans ?_))
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul,Real.norm_of_nonneg (hq i),mul_comm]
    exact mul_le_mul_of_nonneg_right (hb i) (hq i)
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul,Real.norm_of_nonneg (hq i)]

/-- Use the true mixture for Z and density of I times the frozen field G for W.
On an isolated principal envelope the off-group density is transverse.
For comparison with a constant on an ordinary band, take I empty. -/
theorem spatial_comparison_group (hx : a ≤ x)
    (I : Finset ι) (q : ι → ℝ → ℝ) (T : ι → GasMatrix) (G : GasMatrix)
    (hc : ∀ i, Continuous (q i)) (hq : ∀ i y, 0 ≤ q i y) (hi : ∀ i, Integrable (q i))
    (hK : 0 < K) (hT : ∀ i, ‖T i‖ ≤ K) (hv : (∑ i, ∫ y, q i y) ≤ 2*V)
    (hz : ∀ y, HasDerivAt Z (Z y * mixR (fun i => q i y) T) y)
    (hw : ∀ y, HasDerivAt W (W y * ((∑ i ∈ I, q i y) • G)) y)
    (he : Z a = W a) (hb : ∀ y ∈ Icc a x, ‖W y‖ ≤ B) :
    ‖Z x - W x‖ ≤ B * exp (2*K*V) *
      (K * (∫ t in a..x, ∑ i ∈ Iᶜ, q i t) +
        ∑ i ∈ I, ∫ t in a..x, q i t * ‖T i - G‖) := by
  let R := fun y => mixR (fun i => q i y) T
  let A := fun y => (∑ i ∈ I, q i y) • G
  have hR : Continuous R := continuous_finsetSum _ fun i _ => (hc i).smul continuous_const
  have hA : Continuous A := (continuous_finsetSum _ fun i _ => hc i).smul continuous_const
  have hB := (norm_nonneg _).trans (hb a (left_mem_Icc.mpr hx))
  obtain ⟨hi',hv'⟩ := mix_integral q T hq hi hK hT hv
  have h1 : (∫ t in a..x, ‖R t‖) ≤ 2*K*V := by
    rw [intervalIntegral.integral_of_le hx]
    exact (setIntegral_le_integral hi'.norm (Eventually.of_forall fun _ => norm_nonneg _)).trans hv'
  refine (spatial_comparison hx hR hA hz hw he hb).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h1) hB) ?_
      (intervalIntegral.integral_nonneg hx (fun _ _ => norm_nonneg _)) (by positivity))
  have hq' : Continuous (fun t => ∑ i ∈ Iᶜ, q i t) := continuous_finsetSum _ fun i _ => hc i
  have hd : Continuous (fun t => ∑ i ∈ I, q i t * ‖T i - G‖) :=
    continuous_finsetSum _ fun i _ => (hc i).mul continuous_const
  calc
    _ ≤ ∫ t in a..x, K * (∑ i ∈ Iᶜ, q i t) + ∑ i ∈ I, q i t * ‖T i - G‖ := by
      refine intervalIntegral.integral_mono_on hx ((hR.sub hA).norm.intervalIntegrable a x)
        (((continuous_const.mul hq').add hd).intervalIntegrable a x) ?_
      exact fun t _ => frozen_discrepancy I (fun i => q i t) T G (fun i => hq i t) hT
    _ = _ := by
      rw [intervalIntegral.integral_add (f := fun t => K * ∑ i ∈ Iᶜ, q i t)
        ((continuous_const.mul hq').intervalIntegrable a x)
        (hd.intervalIntegrable a x), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum (f := fun i t => q i t * ‖T i - G‖)
          (fun i _ => ((hc i).mul continuous_const).intervalIntegrable a x)]

omit [DecidableEq ι] in
/-- For an ordinary band the constant reference is taken at its centre,
which may lie on either side of x. -/
theorem spatial_comparison_center (q : ι → ℝ → ℝ) (T : ι → GasMatrix)
    (hc : ∀ i, Continuous (q i)) (hq : ∀ i y, 0 ≤ q i y) (hT : ∀ i, ‖T i‖ ≤ K)
    (hz : ∀ y, HasDerivAt Z (Z y * mixR (fun i => q i y) T) y)
    (hb : ∀ y ∈ uIcc a x, ‖Z y‖ ≤ B) :
    ‖Z x - Z a‖ ≤ B * K * (∫ y in uIoc a x, ∑ i, q i y) := by
  let R := fun y => mixR (fun i => q i y) T
  have hR : Continuous R := continuous_finsetSum _ fun i _ => (hc i).smul continuous_const
  have hZ : Continuous Z := continuous_iff_continuousAt.mpr fun y => (hz y).continuousAt
  have hI : IntervalIntegrable (fun y => Z y * R y) volume a x :=
    (hZ.mul hR).intervalIntegrable a x
  have hQ : Continuous (fun y => ∑ i, q i y) := continuous_finsetSum _ fun i _ => hc i
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hz y) hI,
    ← integral_const_mul]
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  apply integral_mono_ae hI.norm.def' ((hQ.intervalIntegrable a x).def'.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
  have hB := hb y (uIoc_subset_uIcc hy)
  rw [mul_assoc]
  refine (norm_mul_le _ _).trans (mul_le_mul hB ?_ (norm_nonneg _) ((norm_nonneg _).trans hB))
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul,Real.norm_of_nonneg (hq i y),mul_comm]
  exact mul_le_mul_of_nonneg_right (hT i) (hq i y)

/-- Once other groups of the same family miss this envelope, only transverse
labels remain in the off-group term. Their mass may be counted on any larger
neighbourhood. No exclusion is needed for zero-density labels. -/
theorem off_group_transverse {s : Set ℝ} (hx : a ≤ x) (hs : Ioc a x ⊆ s)
    (I D : Finset ι) (q : ι → ℝ → ℝ) (hq : ∀ i y, 0 ≤ q i y)
    (hi : ∀ i, Integrable (q i))
    (hout : ∀ i, i ∉ I → i ∉ D → ∀ y ∈ Ioc a x, q i y = 0) :
    (∫ y in a..x, ∑ i ∈ Iᶜ, q i y) ≤ ∫ y in s, ∑ i ∈ D, q i y := by
  have hint (J : Finset ι) : Integrable (fun y => ∑ i ∈ J, q i y) :=
    integrable_finsetSum _ fun i _ => hi i
  rw [intervalIntegral.integral_of_le hx]
  refine le_trans ?_ (setIntegral_mono_set (hint D).integrableOn
    (Eventually.of_forall fun y => Finset.sum_nonneg fun i _ => hq i y) hs.eventuallySubset)
  apply integral_mono_ae (hint Iᶜ).integrableOn (hint D).integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have h : (∑ i ∈ Iᶜ ∩ D, q i y) = ∑ i ∈ Iᶜ, q i y := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro i hi' h'
    exact hout i (Finset.mem_compl.mp hi') (fun h => h' (Finset.mem_inter.mpr ⟨hi',h⟩)) y hy
  rw [← h]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun i _ _ => hq i y)

end Glass
