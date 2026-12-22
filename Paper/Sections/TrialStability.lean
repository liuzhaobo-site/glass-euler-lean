import Paper.Sections.TrialGronwall
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! §8.4. Parameter dependence when the transition times vary.
Dominating and comparing fields is only necessary along the limit path. -/
open Set Real MeasureTheory Filter
open scoped NNReal Topology
namespace Glass
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : ℝ} {u v : ℝ → E} {K : ℝ≥0}

theorem trial_stability {F : ℕ → ℝ → E → E} {g : ℝ → E → E}
    {U : ℕ → ℝ → E} {B : ℝ → ℝ}
    (hu : ∀ n, AbsolutelyContinuousOnInterval (U n) a b)
    (hv : AbsolutelyContinuousOnInterval v a b)
    (hf : ∀ n, ∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt (U n) (F n s (U n s)) s)
    (hg : ∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt v (g s (v s)) s)
    (hl : ∀ n, ∀ᵐ s ∂volume.restrict (Icc a b), LipschitzWith K (F n s))
    (hi : Tendsto (fun n => U n a) atTop (𝓝 (v a)))
    (hm : ∀ n, AEStronglyMeasurable (fun s => ‖F n s (v s) - g s (v s)‖)
      (volume.restrict (Icc a b)))
    (hB : IntegrableOn B (Icc a b))
    (hb : ∀ n, ∀ᵐ s ∂volume.restrict (Icc a b), ‖F n s (v s) - g s (v s)‖ ≤ B s)
    (he : ∀ᵐ s ∂volume.restrict (Icc a b),
      Tendsto (fun n => F n s (v s)) atTop (𝓝 (g s (v s)))) :
    TendstoUniformlyOn U v atTop (Icc a b) := by
  let r := fun n s => ‖F n s (v s) - g s (v s)‖
  have hx (n) : ∀ᵐ s ∂volume.restrict (Icc a b), ‖r n s‖ ≤ B s := by
    simpa only [r,norm_norm] using hb n
  have hr : Tendsto (fun n => ∫ s in Icc a b, r n s) atTop (𝓝 0) := by
    have hlim : ∀ᵐ s ∂volume.restrict (Icc a b), Tendsto (fun n => r n s) atTop (𝓝 0) := by
      filter_upwards [he] with s hs
      simpa only [r,sub_self,norm_zero] using (hs.sub_const (g s (v s))).norm
    simpa using tendsto_integral_of_dominated_convergence B hm hB hx hlim
  have ht := (((hi.sub_const (v a)).norm.add hr).mul_const (exp ((b-a)*(K:ℝ))))
  simp only [sub_self,norm_zero,zero_add,zero_mul] at ht
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  intro t h
  rw [dist_comm,dist_eq_norm]
  exact (trial_gronwall h (hu n) hv (hf n) hg (hl n)
    (hB.mono' (hm n) (hx n))).trans_lt hn

end Glass
