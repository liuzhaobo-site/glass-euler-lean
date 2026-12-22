import Paper.Sections.Inverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue

/-! §8. Signed logarithmic correction to an acoustic endpoint speed. -/
noncomputable section
open Real Set
open scoped ContDiff
namespace Glass

variable {γ σ m : ℝ}

/-- The sign is +1 for the a family and −1 for the d family. -/
def kick (γ σ m : ℝ) := σ * log (chi γ (σ*m))

@[simp] theorem kick_zero (γ σ : ℝ) : kick γ σ 0 = 0 := by simp [kick]

theorem kick_deriv (hg : 1 < γ) (hs : σ = 1 ∨ σ = -1) (x : ℝ) :
    HasDerivAt (kick γ σ) (deriv (fun y => log (chi γ y)) (σ*x)) x := by
  have h := ((logChi_smooth hg).differentiable (by simp) (σ*x)).hasDerivAt
  convert (h.comp x ((hasDerivAt_id' x).const_mul σ)).const_mul σ using 1
  · rfl
  · rcases hs with rfl | rfl <;> ring

theorem kick_bounds (hg : 1 < γ) (hs : σ = 1 ∨ σ = -1) (hm : 0 ≤ m) :
    0 ≤ kick γ σ m ∧ kick γ σ m ≤ m/2 := by
  have hd : Differentiable ℝ (kick γ σ) := fun x => (kick_deriv hg hs x).differentiableAt
  have h (x : ℝ) : 0 ≤ deriv (kick γ σ) x ∧ deriv (kick γ σ) x ≤ 1/2 := by
    rw [(kick_deriv hg hs x).deriv]
    exact ⟨(logChi_bounds hg _).1.le, (logChi_bounds hg _).2.le⟩
  have hl := mul_sub_le_image_sub_of_le_deriv hd (fun x => (h x).1) hm
  have hr := image_sub_le_mul_sub_of_deriv_le hd (fun x => (h x).2) hm
  constructor <;> linarith [kick_zero γ σ]

private def endpointSlope (γ x : ℝ) :=
  (1-alpha γ)*exp x/(2*(alpha γ+(1-alpha γ)*exp x))

private theorem endpointSlope_eq (hg : 1 < γ) (x : ℝ) :
    deriv (fun y => log (chi γ y)) x = endpointSlope γ x := by
  have hc := chi_pos hg x
  obtain ⟨ha,ha'⟩ := alpha_bounds hg
  have hn : 0 < 1-alpha γ := by linarith
  have hr : alpha γ + (1-alpha γ)*exp x ≠ 0 := by positivity
  have hd : HasDerivAt (chi γ) ((1-alpha γ)*exp x/(2*chi γ x)) x :=
    (((Real.hasDerivAt_exp x).const_mul (1-alpha γ)).const_add (alpha γ)).sqrt hr
  rw [(hd.log hc.ne').deriv, endpointSlope, ← chi_sq hg x]
  field_simp

private theorem endpointSlope_zero (γ : ℝ) : endpointSlope γ 0 = (1-alpha γ)/2 := by
  rw [endpointSlope, exp_zero, mul_one, show alpha γ + (1-alpha γ) = 1 by ring, mul_one]

theorem kick_deriv_zero (hg : 1 < γ) (hs : σ = 1 ∨ σ = -1) :
    HasDerivAt (kick γ σ) ((1-alpha γ)/2) 0 := by
  simpa only [mul_zero, endpointSlope_eq hg, endpointSlope_zero] using kick_deriv hg hs 0

private theorem endpointSlope_rate (hg : 1 < γ) (x : ℝ) :
    HasDerivAt (endpointSlope γ)
      (alpha γ * ((1-alpha γ)*exp x) / (2*(alpha γ + (1-alpha γ)*exp x)^2)) x := by
  let w := fun t => (1-alpha γ)*exp t
  obtain ⟨ha,ha'⟩ := alpha_bounds hg
  have hn : 0 < 1-alpha γ := by linarith
  have hpos : 0 < w x := by unfold w; positivity
  have hw : HasDerivAt w (w x) x := (Real.hasDerivAt_exp x).const_mul _
  have hp : 2 * (alpha γ + w x) ≠ 0 := by positivity
  have hd := hw.fun_div ((hw.const_add (alpha γ)).const_mul 2) hp
  convert hd using 1
  · rfl
  · change alpha γ * w x / (2 * (alpha γ+w x)^2) =
      (w x * (2 * (alpha γ+w x)) - w x * (2*w x)) / (2*(alpha γ+w x))^2
    field_simp
    ring

private theorem endpointSlope_lip (hg : 1 < γ) (x : ℝ) :
    ‖endpointSlope γ x - endpointSlope γ 0‖ ≤ 1/8 * |x| := by
  have hb (t : ℝ) : ‖deriv (endpointSlope γ) t‖ ≤ 1/8 := by
    obtain ⟨ha,ha'⟩ := alpha_bounds hg
    have hn : 0 < 1-alpha γ := by linarith
    rw [(endpointSlope_rate hg t).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [sq_nonneg (alpha γ - (1-alpha γ)*exp t)]
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (endpointSlope_rate hg t).differentiableAt) (fun t _ => hb t)
    (mem_univ (0:ℝ)) (mem_univ x)
  simpa only [sub_zero, Real.norm_eq_abs] using h

/-- Uniform in both families and in γ. No upper cutoff on the mass is needed. -/
theorem kick_quadratic (hg : 1 < γ) (hs : σ = 1 ∨ σ = -1) (hm : 0 ≤ m) :
    |kick γ σ m - (1-alpha γ)/2*m| ≤ 1/8*m^2 := by
  let f := fun x => kick γ σ x - (1-alpha γ)/2*x
  have hd (x : ℝ) : HasDerivAt f (endpointSlope γ (σ*x) - endpointSlope γ 0) x := by
    have h := kick_deriv hg hs x
    rw [endpointSlope_eq hg] at h
    simpa only [f, endpointSlope_zero, mul_one] using
      h.fun_sub ((hasDerivAt_id' x).const_mul ((1-alpha γ)/2))
  have hb (x : ℝ) (hx : x ∈ Icc 0 m) : ‖deriv f x‖ ≤ 1/8*m := by
    rw [(hd x).deriv]
    refine (endpointSlope_lip hg (σ*x)).trans ?_
    rw [abs_mul, show |σ| = 1 by rcases hs with rfl | rfl <;> simp, one_mul, abs_of_nonneg hx.1]
    exact mul_le_mul_of_nonneg_left hx.2 (by norm_num)
  have hi := (convex_Icc (0:ℝ) m).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hd x).differentiableAt) hb (left_mem_Icc.mpr hm) (right_mem_Icc.mpr hm)
  simpa only [f, kick_zero, mul_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hm,
    mul_assoc, pow_two] using hi

theorem kick_taylor (hg : 1 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ m ∈ Icc (0:ℝ) 1,
      |kick γ σ m - (1-alpha γ)/2*m| ≤ C*m^2 :=
  ⟨1/8, by norm_num, fun _ hs _ hm => kick_quadratic hg hs hm.1⟩

/-- Undo the signed logarithm using the common speed cap. -/
theorem signed_speed_lower {u v K : ℝ} (hs : σ = 1 ∨ σ = -1)
    (hu : 0 < u) (hv : 0 < v) (hu' : u ≤ 3/2) (hv' : v ≤ 3/2)
    (hK : 0 ≤ K) (h : -K ≤ σ*(log v-log u)) : -(3/2)*K ≤ σ*(v-u) := by
  have aux (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 3/2)
      (hl : -K ≤ log b-log a) : -(3/2)*K ≤ b-a := by
    have hr := log_le_sub_one_of_pos (div_pos hb ha)
    rw [log_div hb.ne' ha.ne'] at hr
    have he : 1-K ≤ b/a := by linarith
    linarith only [(le_div_iff₀ ha).mp he, mul_le_mul_of_nonneg_right ha' hK]
  rcases hs with rfl | rfl
  · linarith only [aux u v hu hv hu' (by linarith only [h])]
  · linarith only [aux v u hv hu hv' (by linarith only [h])]

end Glass

