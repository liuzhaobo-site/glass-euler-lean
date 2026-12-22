import RNSquare12
import ScaleAtom12
import Mathlib.MeasureTheory.Measure.Support

/-! Vanishing relative pressure variation is impossible at an acoustic jump.
No comparison between entropy and pressure is used. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff ENNReal
namespace Glass.JumpSign12
open New12 EntropyLocal12
variable {γ L T ρ s : ℝ} {U : Path} {μ ν : Measure Plane} {p u v : State} {z : Plane}

private theorem vanish [IsFiniteMeasure μ] (hs : z ∈ μ.support)
    (hm : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, μ.real (closedBall z r) ≤ C*r)
    (h : Tendsto (fun r => ν (closedBall z r) / μ (closedBall z r)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ => r⁻¹ * ν.real (closedBall z (2*r))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hc,hm⟩ := hm
  have hd : Tendsto (fun r : ℝ => 2*r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have i : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using i.const_mul (2:ℝ)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos (by norm_num : (0:ℝ) < 2) (show 0 < r from hr)
  have h' := (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h.comp hd))).mul_const (2*C)
  rw [ENNReal.toReal_zero,zero_mul] at h'
  refine squeeze_zero' ?_ ?_ h'
  · filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    exact mul_nonneg (inv_nonneg.mpr hr.le) measureReal_nonneg
  filter_upwards [self_mem_nhdsWithin,hd.eventually hm] with r hr hC
  change 0 < r at hr
  let A := closedBall z (2*r)
  have hA : 0 < μ.real A := ENNReal.toReal_pos
    ((Measure.mem_support_iff_forall z).mp hs A (closedBall_mem_nhds _ (by positivity))).ne'
    (measure_ne_top _ _)
  simp only [Function.comp_apply,ENNReal.toReal_div]
  change r⁻¹ * ν.real A ≤ ν.real A / μ.real A * (2*C)
  rw [← mul_div_right_comm,le_div_iff₀ hA,inv_mul_eq_div,div_mul_eq_mul_div,div_le_iff₀ hr]
  exact (mul_le_mul_of_nonneg_left hC (measureReal_nonneg (μ:=ν) (s:=A))).trans_eq (by ring)

theorem pressure_nonzero (hg : 1 < γ) (ha : Admissible γ L T U) (hb : Budget L T p ρ U)
    (hn : VariationMeasure L T (logP γ U) (0,1) ν)
    (hz : z ∈ strip L T) (ht : Tangent U z (frontPath s (1-s) u v))
    (hq : 0 < |Real.log (pressure γ v)-Real.log (pressure γ u)|)
    [IsFiniteMeasure μ] (hs : z ∈ μ.support)
    (hm : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, μ.real (closedBall z r) ≤ C*r)
    (h : Tendsto (fun r => ν (closedBall z r) / μ (closedBall z r)) (𝓝[>] 0) (𝓝 0)) :
    False := by
  have : IsFiniteMeasure ν := hn.1
  have H : (1,1) ∈ strip 2 2 := by norm_num [strip]
  have ho : IsOpen (strip 2 2) := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨φ,hS,hK,hD,hB,he⟩ := exists_contDiff_tsupport_subset (n:=⊤) (ho.mem_nhds H)
  have hφ : IsTest 2 2 φ := ⟨hD,hK,hS⟩
  have hI := line_pos hφ (fun _ => (hB (mem_range_self _)).1) he
    (fun t => (t,1-s+s*t)) (by fun_prop) (by simp) (fun _ h => h.1)
  obtain ⟨r,hr,_,h₂⟩ := atom_limit_derivs hg ha hb hz ht hφ
  have h₃ := (vanish hs hm h).comp hr
  refine mul_ne_zero (abs_pos.mp hq) hI.ne' (tendsto_nhds_unique h₂ ?_)
  refine squeeze_zero_norm' ?_ h₃
  filter_upwards [hr.eventually (atom_test hz hφ),hr.eventually self_mem_nhdsWithin] with n hp hrn
  change 0 < r n at hrn
  have htest : EntropyLocal12.UnitTest L T (ball z (2*r n)) (atomTest z φ (r n)) := by
    refine ⟨hp.1,(closure_minimal hp.2.1 isClosed_closedBall).trans
      (closedBall_subset_ball (by linarith)),?_⟩
    intro y
    have hy := hB (mem_range_self (dilateMap (r n)⁻¹ (y + (-(z.1-r n,z.2-r n)))))
    exact abs_le.mpr ⟨(by norm_num : -(1:ℝ) ≤ 0).trans hy.1,hy.2⟩
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hrn),derivTest,abs_neg]
  exact mul_le_mul_of_nonneg_left ((hn.test isOpen_ball htest).trans
    (measureReal_mono ball_subset_closedBall)) (inv_nonneg.mpr hrn.le)

end Glass.JumpSign12
