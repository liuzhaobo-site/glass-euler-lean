import Completion12
import WindowTrial12
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The horizontal Lipschitz estimate also holds globally, including
on intervals of evolution obtained by cutting at an interior time. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass.Cauchy12
open New12 Initial12 Evolution12
variable {γ X H T D r : ℝ} {K : Set Point} {f : Data}

theorem whole_le {U V : Profile} {D : ℝ}
    (hu : Integrable (fun x => U x-reference γ))
    (hv : Integrable (fun x => V x-reference γ))
    (h : ∀ z L : ℝ, 0 < L → l1 L (fun x => U (x+z)) (fun x => V (x+z)) ≤ D) :
    whole U V ≤ D := by
  let G := fun x => ‖U x - V x‖
  have hi : Integrable G := by
    simpa only [G,Pi.sub_apply,sub_sub_sub_cancel_right] using (hu.sub hv).norm
  have hl := intervalIntegral_tendsto_integral hi
    (show Tendsto (fun n : ℝ => -n) atTop atBot from tendsto_neg_atTop_atBot)
    (show Tendsto (fun n : ℝ => n) atTop atTop from tendsto_id)
  apply le_of_tendsto hl
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
  have h₀ := h (-n) (2*n) (by positivity)
  have he := intervalIntegral.integral_comp_add_right G (-n) (a := 0) (b := 2*n)
  rw [zero_add,show 2*n + -n = n by ring,intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*n),
    integral_Ioc_eq_integral_Ioo] at he
  exact he.ge.trans h₀

theorem whole_time (hg : 1 < γ) (hk : IsCompact K) :
    ∃ D : ℝ, 0 < D ∧ ∀ {X H δ B : ℝ} {U : Path}, Actual γ X H δ B K U →
      ∀ s ∈ Icc (0:ℝ) 8, ∀ t ∈ Icc (0:ℝ) 8,
        whole (U t) (U s) ≤ (D*H)* |t-s| := by
  obtain ⟨C,hC,est⟩ := anchored_estimates hg hk
  refine ⟨4*C,by positivity,?_⟩
  intro X H δ B U hu s hs t ht
  apply whole_le (hu.integrable_shift t ht) (hu.integrable_shift s hs)
  intro z L _
  have ho := observe_trial hu z L
  have hl := (est (by norm_num : (0:ℝ) < 8) (by norm_num : (0:ℝ) ≤ 2)
    (show H + min B H ≤ 2*H by linarith only [min_le_right B H]) ho.2.2).2 s hs t ht
  exact hl.trans_eq (by ring)

theorem operator_time (hg : 1 < γ) (hk : IsCompact K) :
    ∃ D : ℝ, 0 < D ∧ ∀ H T : ℝ, 0 < T → MixedGrid12.Later γ H K T →
    ∀ {X r : ℝ} {f : Data}, Domain γ X H K r f →
    ∀ s ∈ Icc (0:ℝ) r, ∀ t ∈ Icc (0:ℝ) r,
      dist (op γ X H K t f) (op γ X H K s f) ≤ D*H* |t-s| := by
  obtain ⟨D,hD,est⟩ := whole_time hg hk
  refine ⟨D,hD,?_⟩
  intro H T hT h X r f hf s hs t ht
  obtain ⟨a⟩ := hf.2
  apply le_of_tendsto ((a.tendsto hT h ht).dist (a.tendsto hT h hs))
  filter_upwards with n
  have hx (w : ℝ) (hw : w ∈ Icc 0 r) : a.u n+w ∈ Icc (0:ℝ) 8 :=
    ⟨add_nonneg (a.left n) hw.1,(add_le_add_right hw.2 _).trans (a.right n)⟩
  have he := est (a.actual n) _ (hx s hs) _ (hx t ht)
  rw [add_sub_add_left_eq_sub] at he
  exact (data_dist (a.int ht n) (a.int hs n)).le.trans he

end Glass.Cauchy12
