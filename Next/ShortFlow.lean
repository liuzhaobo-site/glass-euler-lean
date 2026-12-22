import Next.VariationDeriv
import Next.LabelTrajectory
import Next.SlopeIntegral
import Next.TimeOrbit
import Next.TwoPartial

noncomputable section
open Set
namespace Glass.Tilt

def pairFlow (X : Labels) (i : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  orbit X i p.1 p.2

def smoothFlow (h : ℝ) (F : Velocities) (X P : Labels) : Prop :=
  ∀ i (p : ℝ × ℝ), p.1 ∈ Ioo (-h) h → ContDiffAt ℝ 1 (pairFlow X i) p ∧
    ∀ v : ℝ × ℝ, fderiv ℝ (pairFlow X i) p v =
      v.1 • transported F X i p + v.2 • P i p

variable {A M h : ℝ} {w : Bool → ℝ → ℝ} {F : Velocities}

theorem short_flow (ha : 0 < A) (hm : 1 ≤ M) (hh : 0 < h)
    (hs : A*(8*M+3)*h ≤ 1/2)
    (hw : ∀ i, ContDiff ℝ 1 (w i)) (hu : ∀ i, UniformContinuous (fderiv ℝ (w i)))
    (hb : ∃ B : ℝ, ∀ i x, |w i x| ≤ B)
    (hdw : ∀ i x, ‖fderiv ℝ (w i) x‖ ≤ M-1)
    (hf : ∀ i, ContDiff ℝ 1 (F i)) (hv : ∀ i, UniformContinuous (fderiv ℝ (F i)))
    (hF : ∀ i p, ‖F i p‖ ≤ A) (hd : ∀ i p, ‖fderiv ℝ (F i) p‖ ≤ A) :
    ∃ X P : Labels, admissible M X ∧ slopeBox M P ∧ trajectoryEq h w F X ∧
      variationEq h w F X P ∧ smoothFlow h F X P := by
  have hs' : A*(1+4*M)*h ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show 1+4*M ≤ 8*M+3 by linarith only [hm]) ha.le) hh.le).trans hs
  have hwl : ∀ i x y, |w i x-w i y| ≤ (M-1)*|x-y| := by
    intro i x y
    rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
    exact (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => (hw i).differentiable one_ne_zero z) (fun z _ => hdw i z)
        (mem_univ y) (mem_univ x)
  have hfl : ∀ i x y, dist (F i x) (F i y) ≤ A*dist x y := by
    intro i x y
    rw [dist_eq_norm_sub,dist_eq_norm_sub]
    exact (convex_univ : Convex ℝ (univ : Set (ℝ × ℝ × ℝ))).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hf i).differentiable one_ne_zero z) (fun z _ => hd i z)
      (mem_univ y) (mem_univ x)
  obtain ⟨X,hx,hq⟩ := labels_exist ha hm hh.le hs' w (fun i => (hw i).continuous) hb hwl
    F (fun i => (hf i).continuous) hF hfl
  change trajectoryEq h w F X at hq
  have hw' : ∀ i, Continuous (deriv (w i)) :=
    fun i => (hu i).continuous.clm_apply continuous_const
  have hb' : ∀ i x, |deriv (w i) x| ≤ M-1 := by
    intro i x
    rw [← Real.norm_eq_abs,norm_deriv_eq_norm_fderiv]
    exact hdw i x
  obtain ⟨P,hp,hr⟩ := slopes_exist ha hm hh.le hs hx (fun i => deriv (w i)) hw' hb'
    (fun i => fderiv ℝ (F i)) (fun i => (hv i).continuous) hd
  change variationEq h w F X P at hr
  refine ⟨X,P,hx,hp,hq,hr,?_⟩
  intro i
  have hc : Continuous (transported F X i) := (hf i).continuous.comp (hx.args_cont i)
  exact two_partial (f := pairFlow X i) (s := Prod.fst ⁻¹' Ioo (-h) h)
    (isOpen_Ioo.preimage continuous_fst) hc.continuousOn (P i).continuous.continuousOn
    (fun p h => time_orbit (i := i) (w := w i) hc (hq i) h p.2)
    (fun p h => variation_deriv hx hp hm ha hh.le hs hw hu hf hv hd hq hr i
      (Ioo_subset_Icc_self h) p.2)

end Glass.Tilt

