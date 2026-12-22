import Next.CutoffMass
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Finset Filter MeasureTheory
open scoped Topology
namespace Glass.MeetingOrder

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} {L R : ℕ → Finset ι}

/-- Current signed label contributions, with inactive labels assigned zero. -/
noncomputable def phantomTotal (H : MeetingOrder ι N L R) (u : ι → ℝ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => H.family i = 3), |u i|

theorem phantom_bound (H : MeetingOrder ι N L R) (w : ι → ℝ) (g : ι → ℕ)
    (hw : ∀ i, 0 ≤ w i) {C : ℝ} (hc : 0 ≤ C) (hs : 8*C*H.stock w 0 ≤ 1)
    (hborn : ∀ i, H.born i ≤ N) (hz : ∀ i, H.born i = 0 → g i = 0)
    (hcost : ∀ k < N, (∑ i ∈ univ.filter (fun i => H.born i = k+1), w i) ≤
      C * (∑ i ∈ L k, w i) * (∑ j ∈ R k, w j))
    (horder : ∀ k < N, ∀ i, H.born i = k+1 → ∀ l ∈ L k, ∀ m ∈ R k,
      g i ≤ max (g l) (g m) + 1)
    {n : ℕ} (hcut : ∀ i, H.family i = 3 → n ≤ g i)
    {V : ℝ} (hV : H.stock w 0 ≤ V) (u : ι → ℝ) (hu : ∀ i, H.family i = 3 → |u i| ≤ w i) :
    H.phantomTotal u ≤ (1/2:ℝ)^n * (2*V) := by
  have h := (H.cutoff_mass w g hw hc hs hborn hz hcost horder).2 n
  unfold phantomTotal
  refine (sum_le_sum (fun i hi => hu i (mem_filter.mp hi).2)).trans ?_
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hV zero_le_two) (by positivity)))
  exact sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_filter.mpr ⟨mem_univ _,hcut i (mem_filter.mp hi).2⟩)
    (fun i _ _ => hw i)

end

private theorem phantom_errors {P : ℕ → ℝ → ℝ} {B : ℕ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hn : ∀ n t, 0 ≤ P n t)
    (hp : ∀ n, ∀ t ∈ Set.Icc 0 T, P n t ≤ B n) (hb : Tendsto B atTop (𝓝 0)) :
    TendstoUniformlyOn P (fun _ => 0) atTop (Set.Icc 0 T) ∧
    ∀ d : ℝ, TendstoUniformlyOn (fun n t => |d| * P n t) (fun _ => 0) atTop (Set.Icc 0 T) ∧
      ((∀ n, AEStronglyMeasurable (P n) (volume.restrict (Set.Icc 0 T))) →
        (∀ n, IntegrableOn (fun t => |d| * P n t) (Set.Icc 0 T) ∧
          (∫ t in Set.Icc 0 T, |d| * P n t) ≤ T * (|d| * B n)) ∧
        Tendsto (fun n => ∫ t in Set.Icc 0 T, |d| * P n t) atTop (𝓝 0)) := by
  constructor
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [hb.eventually (gt_mem_nhds hε)] with n hn' t ht
    rw [dist_zero_left,Real.norm_eq_abs,abs_of_nonneg (hn n t)]
    exact (hp n t ht).trans_lt hn'
  intro d
  have hd : Tendsto (fun n => |d| * B n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hb.const_mul |d|
  have hpos (n t) := mul_nonneg (abs_nonneg d) (hn n t)
  have hle (n) (t) (ht : t ∈ Set.Icc 0 T) :=
    mul_le_mul_of_nonneg_left (hp n t ht) (abs_nonneg d)
  constructor
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [hd.eventually (gt_mem_nhds hε)] with n hn' t ht
    rw [dist_zero_left,Real.norm_eq_abs,abs_of_nonneg (hpos n t)]
    exact (hle n t ht).trans_lt hn'
  intro hm
  have hi (n) : IntegrableOn (fun t => |d| * P n t) (Set.Icc 0 T) ∧
      (∫ t in Set.Icc 0 T, |d| * P n t) ≤ T * (|d| * B n) := by
    have hi : IntegrableOn (fun t => |d| * P n t) (Set.Icc 0 T) := by
      refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top
        ((hm n).const_mul |d|) (|d| * B n) (ae_restrict_of_forall_mem measurableSet_Icc ?_)
      intro t ht
      rw [Real.norm_eq_abs,abs_of_nonneg (hpos n t)]
      exact hle n t ht
    refine ⟨hi,(setIntegral_mono_on hi (integrable_const (|d| * B n))
      measurableSet_Icc (hle n)).trans_eq ?_⟩
    rw [setIntegral_const,Real.volume_real_Icc_of_le hT,sub_zero,smul_eq_mul]
  refine ⟨hi,squeeze_zero (fun n => integral_nonneg (hpos n)) (fun n => (hi n).2) ?_⟩
  simpa only [mul_zero] using hd.const_mul T

/-- Event counts, label types and birth constants may all depend on the
cutoff. The same initial mass bound works for the entire sequence. -/
theorem phantom_limit {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    {N : ℕ → ℕ} {L R : ∀ n, ℕ → Finset (ι n)}
    (H : ∀ n, MeetingOrder (ι n) (N n) (L n) (R n))
    (w : ∀ n, ι n → ℝ) (g : ∀ n, ι n → ℕ)
    (hw : ∀ n i, 0 ≤ w n i) {C : ℕ → ℝ} (hc : ∀ n, 0 ≤ C n)
    (hs : ∀ n, 8*C n*(H n).stock (w n) 0 ≤ 1)
    (hborn : ∀ n i, (H n).born i ≤ N n) (hz : ∀ n i, (H n).born i = 0 → g n i = 0)
    (hcost : ∀ n, ∀ k < N n,
      (∑ i ∈ univ.filter (fun i => (H n).born i = k+1), w n i) ≤
      C n * (∑ i ∈ L n k, w n i) * (∑ j ∈ R n k, w n j))
    (horder : ∀ n, ∀ k < N n, ∀ i, (H n).born i = k+1 →
      ∀ l ∈ L n k, ∀ m ∈ R n k, g n i ≤ max (g n l) (g n m) + 1)
    (hcut : ∀ n i, (H n).family i = 3 → n ≤ g n i)
    {V : ℝ} (hV : ∀ n, (H n).stock (w n) 0 ≤ V) {T : ℝ} (hT : 0 ≤ T)
    (u : ∀ n, ℝ → ι n → ℝ)
    (hu : ∀ n, ∀ t ∈ Set.Icc 0 T, ∀ i, (H n).family i = 3 → |u n t i| ≤ w n i) :
    let P := fun n t => (H n).phantomTotal (u n t)
    let B := fun n : ℕ => (1/2:ℝ)^n * (2*V)
    (∀ n, ∀ t ∈ Set.Icc 0 T, P n t ≤ B n) ∧ Tendsto B atTop (𝓝 0) ∧
    TendstoUniformlyOn P (fun _ => 0) atTop (Set.Icc 0 T) ∧
    ∀ d : ℝ, TendstoUniformlyOn (fun n t => |d| * P n t) (fun _ => 0) atTop (Set.Icc 0 T) ∧
      ((∀ n, AEStronglyMeasurable (P n) (volume.restrict (Set.Icc 0 T))) →
        (∀ n, IntegrableOn (fun t => |d| * P n t) (Set.Icc 0 T) ∧
          (∫ t in Set.Icc 0 T, |d| * P n t) ≤ T * (|d| * B n)) ∧
        Tendsto (fun n => ∫ t in Set.Icc 0 T, |d| * P n t) atTop (𝓝 0)) := by
  intro P B
  have hb : Tendsto B atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (2*V)
  have hp (n) (t) (ht : t ∈ Set.Icc 0 T) : P n t ≤ B n :=
    (H n).phantom_bound (w n) (g n) (hw n) (hc n) (hs n) (hborn n) (hz n)
      (hcost n) (horder n) (hcut n) (hV n) (u n t) (hu n t ht)
  have hn (n t) : 0 ≤ P n t := sum_nonneg (fun _ _ => abs_nonneg _)
  exact ⟨hp,hb,phantom_errors hT hn hp hb⟩

end Glass.MeetingOrder
