import Paper.Sections.Simple
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! §6.1–6.2. For fixed speed −χ(b), the incoming q and outgoing S
determine the transmitted log pressure uniquely. The signed strength
extension has a global inverse. The compressive regime is the positive
branch of the signed strength. -/
noncomputable section
open Real Set Filter
open scoped ContDiff Topology
namespace Glass
variable {γ : ℝ}

theorem beta_pos (hg : 1 < γ) : 0 < beta γ := by
  have := zero_lt_one.trans hg
  unfold beta
  positivity

theorem alpha_add_beta (hg : 1 < γ) : alpha γ + beta γ = 1/2 := by
  have := zero_lt_one.trans hg
  unfold alpha beta
  field_simp
  ring

theorem logChi_smooth (hg : 1 < γ) :
    ContDiff ℝ ∞ (fun d => log (chi γ d)) := by
  have h : ContDiff ℝ ∞ (fun d : ℝ => alpha γ + (1 - alpha γ)*exp d) := by fun_prop
  have hc : ContDiff ℝ ∞ (chi γ) :=
    h.sqrt (fun d => by rw [← chi_sq hg]; exact (pow_pos (chi_pos hg d) _).ne')
  exact hc.log (fun d => (chi_pos hg d).ne')

theorem logChi_bounds (hg : 1 < γ) (d : ℝ) :
    0 < deriv (fun x => log (chi γ x)) d ∧
      deriv (fun x => log (chi γ x)) d < 1/2 := by
  have hc := chi_pos hg d
  obtain ⟨ha,ha'⟩ := alpha_bounds hg
  have hn : 0 < 1-alpha γ := by linarith
  have hr : alpha γ + (1-alpha γ)*exp d ≠ 0 := by positivity
  have hd : HasDerivAt (chi γ) ((1-alpha γ)*exp d/(2*chi γ d)) d :=
    (((Real.hasDerivAt_exp d).const_mul (1-alpha γ)).const_add (alpha γ)).sqrt hr
  rw [(hd.log hc.ne').deriv]
  constructor
  · positivity
  · field_simp
    nlinarith [chi_sq hg d]

/-- Strength-dependent term in log(c'χ(−d)). -/
def speedTerm (γ d : ℝ) := (1-alpha γ)*d + log (chi γ (-d))

theorem speedTerm_smooth (hg : 1 < γ) : ContDiff ℝ ∞ (speedTerm γ) :=
  (contDiff_const.mul contDiff_id).add ((logChi_smooth hg).comp contDiff_id.neg)

theorem speedTerm_deriv (hg : 1 < γ) (d : ℝ) :
    HasDerivAt (speedTerm γ) (1-alpha γ-deriv (fun x => log (chi γ x)) (-d)) d := by
  have hl := ((logChi_smooth hg).differentiable (by simp) (-d)).hasDerivAt
  convert ((hasDerivAt_id' d).const_mul (1-alpha γ)).add
    (hl.comp d (hasDerivAt_id' d).neg) using 1
  · rfl
  · ring

theorem speedTerm_bounds (hg : 1 < γ) (d : ℝ) :
    beta γ < deriv (speedTerm γ) d ∧ deriv (speedTerm γ) d < 1-alpha γ := by
  rw [(speedTerm_deriv hg d).deriv]
  obtain ⟨hl,hr⟩ := logChi_bounds hg (-d)
  constructor <;> linarith [alpha_add_beta hg]

private theorem speedTerm_slope (hg : 1 < γ) {x y : ℝ} (h : x ≤ y) :
    beta γ * (y-x) ≤ speedTerm γ y - speedTerm γ x :=
  mul_sub_le_image_sub_of_le_deriv ((speedTerm_smooth hg).differentiable (by simp))
    (fun d => (speedTerm_bounds hg d).1.le) h

theorem speedTerm_mono (hg : 1 < γ) : StrictMono (speedTerm γ) :=
  strictMono_of_deriv_pos fun d => (beta_pos hg).trans (speedTerm_bounds hg d).1

private theorem speedTerm_onto (hg : 1 < γ) : Function.Surjective (speedTerm γ) := by
  intro y
  let r := |y| / beta γ
  have hp := beta_pos hg
  have hr : 0 ≤ r := by unfold r; positivity
  have hy : beta γ * r = |y| := mul_div_cancel₀ _ hp.ne'
  have h0 : speedTerm γ 0 = 0 := by simp [speedTerm]
  have h1 := speedTerm_slope hg (neg_nonpos.mpr hr)
  have h2 := speedTerm_slope hg hr
  have hmem : y ∈ Icc (speedTerm γ (-r)) (speedTerm γ r) := by
    constructor <;> linarith [le_abs_self y,neg_le_abs y]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc ((neg_nonpos.mpr hr).trans hr)
    (speedTerm_smooth hg).continuous.continuousOn hmem
  exact ⟨x,hx⟩

def speedHomeo (hg : 1 < γ) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (speedTerm γ) (speedTerm_mono hg)
    (speedTerm_onto hg)).toHomeomorph

theorem speedInv_smooth (hg : 1 < γ) :
    ContDiff ℝ ∞ ((speedHomeo hg).symm : ℝ → ℝ) :=
  (speedHomeo hg).contDiff_symm_deriv (f' := deriv (speedTerm γ))
    (fun d => ((beta_pos hg).trans (speedTerm_bounds hg d).1).ne')
    (fun d => ((speedTerm_smooth hg).differentiable (by simp) d).hasDerivAt)
    (speedTerm_smooth hg)


/-- Signed temporal log pressure jump with incoming q, outgoing entropy S
and left-moving shock speed −χ(b). -/
def fixedStrength (hg : 1 < γ) (b q S : ℝ) :=
  (speedHomeo hg).symm (log (chi γ b) - log (√γ) - (1-alpha γ)*q + beta γ*S)

def fixedLogP (hg : 1 < γ) (b q S : ℝ) := q + fixedStrength hg b q S

theorem fixedStrength_eq (hg : 1 < γ) (b q S : ℝ) :
    speedTerm γ (fixedStrength hg b q S) =
      log (chi γ b) - log (√γ) - (1-alpha γ)*q + beta γ*S :=
  (speedHomeo hg).apply_symm_apply _

theorem fixedStrength_iff (hg : 1 < γ) (b q S d : ℝ) :
    acousticC γ (q+d) S * chi γ (-d) = chi γ b ↔ d = fixedStrength hg b q S := by
  have h1 := acousticC_pos hg (q+d) S
  have h2 := chi_pos hg (-d)
  have h3 := chi_pos hg b
  have h4 : 0 < √γ := sqrt_pos.2 (zero_lt_one.trans hg)
  have he : speedTerm γ d = speedTerm γ (fixedStrength hg b q S) ↔
      d = fixedStrength hg b q S := (speedTerm_mono hg).injective.eq_iff
  rw [← Real.log_injOn_pos.eq_iff (mul_pos h1 h2) h3,
    log_mul h1.ne' h2.ne', acousticC, cOut, zero_add, log_mul h4.ne' (exp_pos _).ne',
    log_exp, ← he, fixedStrength_eq,
    speedTerm, beta, one_div, inv_mul_eq_div]
  constructor <;> intro h <;> linarith

theorem fixedLogP_iff (hg : 1 < γ) (b q S Q : ℝ) :
    acousticC γ Q S * chi γ (q-Q) = chi γ b ↔ Q = fixedLogP hg b q S := by
  simpa only [add_sub_cancel, neg_sub, sub_eq_iff_eq_add', fixedLogP] using
    fixedStrength_iff hg b q S (Q-q)

theorem fixedStrength_smooth (hg : 1 < γ) (b : ℝ) :
    ContDiff ℝ ∞ (fun y : ℝ × ℝ => fixedStrength hg b y.1 y.2) := by
  apply (speedInv_smooth hg).comp
    (f := fun y : ℝ × ℝ => log (chi γ b) - log (√γ) -
      (1-alpha γ)*y.1 + beta γ*y.2)
  fun_prop

private theorem speedInv_deriv (hg : 1 < γ) (z : ℝ) :
    HasDerivAt (speedHomeo hg).symm
      (deriv (speedTerm γ) ((speedHomeo hg).symm z))⁻¹ z :=
  HasDerivAt.of_local_left_inverse (speedHomeo hg).symm.continuous.continuousAt
    (((speedTerm_smooth hg).differentiable (by simp) _).hasDerivAt)
    ((beta_pos hg).trans (speedTerm_bounds hg _).1).ne'
    (Eventually.of_forall fun _ => (speedHomeo hg).apply_symm_apply _)

/-- The formula on p. 8 holds on the full signed branch, including d=0. -/
theorem fixedLogP_deriv (hg : 1 < γ) (b q S : ℝ) :
    HasDerivAt (fixedLogP hg b q)
      (beta γ / (1-alpha γ - deriv (fun x => log (chi γ x))
        (q - fixedLogP hg b q S))) S := by
  let z := log (chi γ b) - log (√γ) - (1-alpha γ)*q
  have hi : HasDerivAt (fun r => z + beta γ*r) (beta γ) S := by
    simpa only [mul_one] using (((hasDerivAt_id' S).const_mul (beta γ)).const_add z)
  have hs := ((speedInv_deriv hg _).comp S hi).const_add q
  rw [fixedLogP, show q - (q + fixedStrength hg b q S) = -fixedStrength hg b q S by ring,
    ← (speedTerm_deriv hg _).deriv, div_eq_inv_mul]
  exact hs

theorem fixedLogP_bounds (hg : 1 < γ) (b q S : ℝ) :
    beta γ / (1-alpha γ) < deriv (fixedLogP hg b q) S ∧
      deriv (fixedLogP hg b q) S < 1 := by
  have hb := beta_pos hg
  obtain ⟨hl,hu⟩ := speedTerm_bounds hg (fixedStrength hg b q S)
  rw [(fixedLogP_deriv hg b q S).deriv, fixedLogP, show q - (q + fixedStrength hg b q S) = -fixedStrength hg b q S by ring,
    ← (speedTerm_deriv hg _).deriv]
  exact ⟨div_lt_div_of_pos_left hb (hb.trans hl) hu, (div_lt_one (hb.trans hl)).mpr hl⟩


/-- Incoming entropy as a smooth function of the mixed data (q,S'). -/
def incidentEntropy (hg : 1 < γ) (b q S : ℝ) :=
  S - jump γ (fixedStrength hg b q S)

private theorem speed_jump_eq (hg : 1 < γ) (q S d : ℝ) :
    acousticC γ q (S - jump γ d) * chi γ d =
      acousticC γ (q+d) S * chi γ (-d) := by
  have hc := chi_pos hg d
  have hn := chi_pos hg (-d)
  have hp : 0 < √γ := sqrt_pos.2 (zero_lt_one.trans hg)
  have hγ := zero_lt_one.trans hg
  apply Real.log_injOn_pos (mul_pos (acousticC_pos hg _ _) hc)
    (mul_pos (acousticC_pos hg _ _) hn)
  rw [log_mul (acousticC_pos hg _ _).ne' hc.ne',
    log_mul (acousticC_pos hg _ _).ne' hn.ne', acousticC, acousticC, cOut, cOut,
    zero_add, zero_add, log_mul hp.ne' (exp_pos _).ne', log_mul hp.ne' (exp_pos _).ne',
    log_exp, log_exp, jump, log_div hn.ne' hc.ne', alpha]
  field_simp
  ring

/-- Both speed formulas and the entropy law uniquely recover the input and strength.
Velocity is unchanged as a coordinate, and v' is then given by the momentum jump. -/
theorem incidentEntropy_iff (hg : 1 < γ) (b q S d S₀ : ℝ) :
    (acousticC γ q S₀ * chi γ d = chi γ b ∧ S₀ + jump γ d = S) ↔
      d = fixedStrength hg b q S ∧ S₀ = incidentEntropy hg b q S := by
  constructor
  · rintro ⟨hs,he⟩
    have he' : S₀ = S - jump γ d := by linarith
    rw [he', speed_jump_eq hg, fixedStrength_iff hg] at hs
    exact ⟨hs, by rw [he', hs, incidentEntropy]⟩
  · rintro ⟨rfl,rfl⟩
    rw [incidentEntropy, speed_jump_eq hg, fixedStrength_iff hg, sub_add_cancel]
    exact ⟨rfl,rfl⟩

theorem incidentEntropy_smooth (hg : 1 < γ) (b : ℝ) :
    ContDiff ℝ ∞ (fun y : ℝ × ℝ => incidentEntropy hg b y.1 y.2) := by
  have h : ContDiff ℝ ∞ (jump γ) := by
    have he : jump γ = fun x => (γ+1)*x + 2*γ*(log (chi γ (-x)) - log (chi γ x)) := by
      funext x
      rw [jump, log_div (chi_pos hg _).ne' (chi_pos hg _).ne']
    rw [he]
    exact (contDiff_const.mul contDiff_id).add
      (contDiff_const.mul (((logChi_smooth hg).comp contDiff_id.neg).sub (logChi_smooth hg)))
  exact contDiff_snd.sub (h.comp (fixedStrength_smooth hg b))

theorem fixedStrength_lip (hg : 1 < γ) (b q S r R : ℝ) :
    beta γ * |fixedStrength hg b q S - fixedStrength hg b r R| ≤
      (1-alpha γ)*|q-r| + beta γ*|S-R| := by
  have hp : 0 < 1-alpha γ := by linarith [(alpha_bounds hg).2]
  have hb := beta_pos hg
  have h₁ : beta γ * |fixedStrength hg b q S - fixedStrength hg b r R| ≤
      |speedTerm γ (fixedStrength hg b q S) - speedTerm γ (fixedStrength hg b r R)| := by
    rcases le_total (fixedStrength hg b r R) (fixedStrength hg b q S) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact (speedTerm_slope hg h).trans (le_abs_self _)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm]
      exact (speedTerm_slope hg h).trans (le_abs_self _)
  refine h₁.trans ?_
  rw [fixedStrength_eq, fixedStrength_eq]
  convert abs_add_le ((1-alpha γ)*(r-q)) (beta γ*(S-R)) using 1
  · congr 1
    ring
  · rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hb, abs_sub_comm q r]


private theorem jump_lip_one (hg : 1 < γ) (d e : ℝ) :
    |jump γ d - jump γ e| ≤ |d-e| := by
  have hh : ∀ x, deriv (jump γ) x ≤ 1 := by
    intro x
    rw [(jump_deriv hg x).deriv]
    exact sub_le_self _ (by positivity)
  have hdiff : Differentiable ℝ (jump γ) := fun x => (jump_deriv hg x).differentiableAt
  have h (x y : ℝ) (hxy : x ≤ y) : |jump γ y - jump γ x| ≤ |y-x| := by
    rw [abs_of_nonneg (sub_nonneg.mpr ((jump_strictMono hg).monotone hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    simpa using image_sub_le_mul_sub_of_deriv_le hdiff hh hxy
  rcases le_total e d with hd|hd
  · exact h _ _ hd
  · rw [abs_sub_comm, abs_sub_comm d]
    exact h _ _ hd

theorem incidentEntropy_lip (hg : 1 < γ) (b q S r R : ℝ) :
    |incidentEntropy hg b q S - incidentEntropy hg b r R| ≤
      (1-alpha γ) / beta γ * |q-r| + 2 * |S-R| := by
  have hb := beta_pos hg
  have h := fixedStrength_lip hg b q S r R
  unfold incidentEntropy
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add le_rfl (jump_lip_one hg _ _)).trans ?_)
  field_simp
  linarith

private theorem logChi_quarter (hg : 1 < γ) {d : ℝ} (hd : 0 ≤ d) :
    1/4 ≤ deriv (fun x => log (chi γ x)) d := by
  have hc := chi_pos hg d
  obtain ⟨ha,ha'⟩ := alpha_bounds hg
  have hn : 0 < 1-alpha γ := by linarith
  have hr : alpha γ + (1-alpha γ)*exp d ≠ 0 := by positivity
  have h : HasDerivAt (chi γ) ((1-alpha γ)*exp d/(2*chi γ d)) d :=
    (((Real.hasDerivAt_exp d).const_mul (1-alpha γ)).const_add (alpha γ)).sqrt hr
  rw [(h.log hc.ne').deriv]
  have hm := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr hd) hn.le
  field_simp
  nlinarith [chi_sq hg d]

private theorem logChi_slope (hg : 1 < γ) {d e : ℝ} (hd : 0 ≤ d) (h : d ≤ e) :
    1/4 * (e-d) ≤ log (chi γ e) - log (chi γ d) :=
  (convex_Ici (0:ℝ)).mul_sub_le_image_sub_of_le_deriv
    (logChi_smooth hg).continuous.continuousOn
    ((logChi_smooth hg).differentiable (by simp)).differentiableOn
    (fun _ hx => logChi_quarter hg (interior_subset hx)) d hd e (hd.trans h) h

theorem logChi_inverse_lip (hg : 1 < γ) {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) :
    |d-e| ≤ 4*|log (chi γ d) - log (chi γ e)| := by
  rcases le_total d e with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [logChi_slope hg hd h, neg_le_abs (log (chi γ d) - log (chi γ e))]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [logChi_slope hg he h, le_abs_self (log (chi γ d) - log (chi γ e))]

/-- If the logarithm of the incoming sound speed differs from its normalized
value 0 by at most b/8, the unique temporal jump d is compressive and near b. -/
theorem incident_strength (hg : 1 < γ) {b q S : ℝ} (hb : 0 < b)
    (hc : |log (acousticC γ q S)| ≤ b/8) :
    ∃ d, acousticC γ q S * chi γ d = chi γ b ∧
      |d-b| ≤ 4*|log (acousticC γ q S)| ∧ b/2 ≤ d ∧ d ≤ 3*b/2 ∧
      ∀ e, acousticC γ q S * chi γ e = chi γ b → e = d := by
  have h₀ := logChi_slope hg le_rfl hb.le
  simp only [chi_zero, log_one] at h₀
  have h₁ := logChi_slope hg hb.le (show b ≤ 2*b by linarith)
  obtain ⟨hl,hr⟩ := abs_le.mp hc
  have hs : log (chi γ b) - log (acousticC γ q S) ∈
      Icc (log (chi γ 0)) (log (chi γ (2*b))) := by
    rw [chi_zero,log_one]
    constructor <;> linarith
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc (show 0 ≤ 2*b by positivity)
    (logChi_smooth hg).continuous.continuousOn hs
  change log (chi γ d) = log (chi γ b) - log (acousticC γ q S) at he
  have hp := acousticC_pos hg q S
  have heq : acousticC γ q S * chi γ d = chi γ b := by
    apply Real.log_injOn_pos (mul_pos hp (chi_pos hg d)) (chi_pos hg b)
    rw [log_mul hp.ne' (chi_pos hg d).ne',he]
    ring
  have hd' := logChi_inverse_lip hg hd.1 hb.le
  rw [he, sub_right_comm, sub_self, zero_sub, abs_neg] at hd'
  have hl' := (abs_le.mp hd').1
  have hr' := (abs_le.mp hd').2
  refine ⟨d,heq,hd',by linarith,by linarith,?_⟩
  intro e h
  have hmono : StrictMono (fun x => log (chi γ x)) :=
    strictMono_of_deriv_pos fun x => (logChi_bounds hg x).1
  exact hmono.injective (congrArg log (mul_left_cancel₀ hp.ne' (h.trans heq.symm)))


private theorem jump_small_lip (hg : 1 < γ) {b d e : ℝ} (hb : b ≤ 1/4)
    (hd : d ∈ Icc 0 (2*b)) (he : e ∈ Icc 0 (2*b)) :
    |jump γ d - jump γ e| ≤ 8 * shockCoeff γ * b^2 * |d-e| := by
  have hdif : Differentiable ℝ (jump γ) := fun x => (jump_deriv hg x).differentiableAt
  have bound (x : ℝ) (hx : x ∈ interior (Icc 0 (2*b))) :
      deriv (jump γ) x ≤ 8 * shockCoeff γ * b^2 := by
    obtain ⟨h1,h2⟩ := interior_subset hx
    refine (jump_deriv_bounds hg h1 (by linarith)).2.trans ?_
    have hc := shockCoeff_pos hg
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 h2 2)
      (show 0 ≤ 2 * shockCoeff γ by positivity)).trans_eq (by ring)
  have h (x y : ℝ) (hx : x ∈ Icc 0 (2*b)) (hy : y ∈ Icc 0 (2*b)) (hxy : x ≤ y) :
      |jump γ y - jump γ x| ≤ 8 * shockCoeff γ * b^2 * |y-x| := by
    rw [abs_of_nonneg (sub_nonneg.mpr ((jump_strictMono hg).monotone hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact (convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le
      hdif.continuous.continuousOn hdif.differentiableOn bound x hx y hy hxy
  rcases le_total e d with hde|hde
  · exact h _ _ he hd hde
  · rw [abs_sub_comm,abs_sub_comm d]
    exact h _ _ hd he hde

/-- Fixed-speed gains have Lipschitz constant O(b²) on the indicated branch.
The sound-speed logarithm is affine in (q,S). -/
theorem incident_gain_lip (hg : 1 < γ) {b d e q r S R : ℝ} (hb : b ≤ 1/4)
    (hd : d ∈ Icc 0 (2*b)) (he : e ∈ Icc 0 (2*b))
    (hs : acousticC γ q S * chi γ d = chi γ b)
    (ht : acousticC γ r R * chi γ e = chi γ b) :
    |jump γ d - jump γ e| ≤ 32 * shockCoeff γ * b^2 *
      ((1-alpha γ)*|q-r| + beta γ*|S-R|) := by
  have hl := congrArg log (hs.trans ht.symm)
  have hp : 0 < √γ := sqrt_pos.2 (zero_lt_one.trans hg)
  rw [log_mul (acousticC_pos hg _ _).ne' (chi_pos hg _).ne',
    log_mul (acousticC_pos hg _ _).ne' (chi_pos hg _).ne', acousticC, acousticC,
    cOut, cOut, zero_add, zero_add, log_mul hp.ne' (exp_pos _).ne',
    log_mul hp.ne' (exp_pos _).ne', log_exp, log_exp] at hl
  have hc := shockCoeff_pos hg
  have ha : 0 < 1-alpha γ := by linarith [(alpha_bounds hg).2]
  have eq : log (chi γ d) - log (chi γ e) =
      (1-alpha γ)*(r-q) + beta γ*(S-R) := by
    rw [beta,one_div,inv_mul_eq_div,sub_div]
    linarith
  have hz := logChi_inverse_lip hg hd.1 he.1
  rw [eq] at hz
  have hu := abs_add_le ((1-alpha γ)*(r-q)) (beta γ*(S-R))
  rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos (beta_pos hg),abs_sub_comm r q] at hu
  refine (jump_small_lip hg hb hd he).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (hz.trans (mul_le_mul_of_nonneg_left hu (by norm_num)))
    (show 0 ≤ 8 * shockCoeff γ * b^2 by positivity)).trans_eq (by ring)


/-- The fixed speed stays quantitatively below the outgoing speed. -/
theorem transmitted_gap (hg : 1 < γ) {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) :
    d/8 ≤ 1 - chi γ (-d) := by
  have h := Real.add_one_le_exp d
  have hn := exp_pos (-d)
  have he : exp d * exp (-d) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  have hm := mul_le_mul_of_nonneg_right h hn.le
  have hk : d/2 ≤ 1-exp (-d) := by
    have hx := exp_le_one_iff.mpr (neg_nonpos.mpr hd.le)
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hx)]
  have ha := (alpha_bounds hg).2
  have ht : d/4 ≤ 1 - chi γ (-d)^2 := by
    rw [chi_sq hg]
    nlinarith [mul_nonneg (show 0 ≤ 1/2-alpha γ by linarith)
      (show 0 ≤ 1-exp (-d) by linarith)]
  nlinarith [sq_nonneg (1-chi γ (-d))]

private theorem chi_two (hg : 1 < γ) {b : ℝ} (hb : 0 < b) (hu : b ≤ 1/4) :
    chi γ b ≤ 2 := by
  have he : exp b * exp (-b) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  have hm : exp b ≤ 2 := by
    nlinarith [mul_nonneg (exp_pos b).le
      (show 0 ≤ exp (-b)-1/2 by linarith [Real.add_one_le_exp (-b)])]
  have ha := (alpha_bounds hg).1
  nlinarith [chi_sq hg b, mul_nonneg ha.le
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hb.le))]

theorem fixedLogP_along (hg : 1 < γ) (b : ℝ)
    {q S : ℝ → ℝ} {x u w : ℝ} (hq : HasDerivAt q u x) (hs : HasDerivAt S w x) :
    HasDerivAt (fun y => fixedLogP hg b (q y) (S y))
      ((beta γ*w - deriv (fun z => log (chi γ z)) (-fixedStrength hg b (q x) (S x))*u) /
        deriv (speedTerm γ) (fixedStrength hg b (q x) (S x))) x := by
  have ht := (((hq.const_mul (1-alpha γ)).const_sub
    (log (chi γ b) - log (√γ))).add (hs.const_mul (beta γ)))
  have hp := (beta_pos hg).trans (speedTerm_bounds hg (fixedStrength hg b (q x) (S x))).1
  convert hq.add ((speedInv_deriv hg _).comp x ht) using 1
  · rfl
  · change _ = u + (deriv (speedTerm γ) (fixedStrength hg b (q x) (S x)))⁻¹ *
      (-((1-alpha γ)*u) + beta γ*w)
    field_simp
    rw [(speedTerm_deriv hg _).deriv]
    ring

private theorem transmission_slope (hg : 1 < γ) (d : ℝ) {u w : ℝ}
    (hw : w ≤ 0) (hu : |u| ≤ beta γ*(-w)) :
    let z := (beta γ*w - deriv (fun z => log (chi γ z)) (-d)*u) /
      deriv (speedTerm γ) d
    beta γ/2 * (-w) ≤ -z ∧ -z ≤ 2 * (-w) := by
  have hb := beta_pos hg
  obtain ⟨hl,hr⟩ := speedTerm_bounds hg d
  have hp := hb.trans hl
  obtain ⟨ha,ha'⟩ := logChi_bounds hg (-d)
  have ht := (alpha_bounds hg).1
  have hm : deriv (fun z => log (chi γ z)) (-d)*u ∈
      Icc (-(beta γ/2 * (-w))) (beta γ/2 * (-w)) := by
    rw [mem_Icc,← abs_le,abs_mul,abs_of_pos ha]
    exact (mul_le_mul ha'.le hu (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  dsimp only
  rw [← neg_div,le_div_iff₀ hp,div_le_iff₀ hp]
  have hpw := neg_nonneg.mpr hw
  constructor
  · nlinarith [hm.1, mul_le_mul_of_nonneg_left
      (show deriv (speedTerm γ) d ≤ 1 by linarith) (show 0 ≤ beta γ/2*(-w) by positivity)]
  · nlinarith [hm.2, mul_le_mul_of_nonneg_right hl.le hpw]


private theorem transmission_velocity {b c s r P Q u v y A B : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) (hs' : s ≤ 2)
    (hr : s = c*r) (hgap : b/16 ≤ 1-r) (hp : 1/2 ≤ P) (hPQ : P ≤ Q)
    (ha : 0 ≤ A) (hB : 0 ≤ B) (hu : |u| ≤ B/160*b*A) (hv : |v| ≤ B/160*b*A)
    (hy : Q*(B/2*A) ≤ -y) :
    |y|/c ≤ v - (y-P*u)/s := by
  have hq : 0 < Q := by linarith
  have hp' : 0 < P := by linarith
  have hy' : y ≤ 0 := by linarith [show 0 ≤ Q*(B/2*A) by positivity]
  have hd : (s + P) * (B/160*b*A) ≤ b/16 * (Q*(B/2*A)) := by
    have h := mul_le_mul_of_nonneg_right (show s+P ≤ 5*Q by linarith)
      (show 0 ≤ B/160*b*A by positivity)
    exact h.trans_eq (by ring)
  have hv' := mul_le_mul_of_nonneg_left (abs_le.mp hv).1 hs.le
  have hu' := mul_le_mul_of_nonneg_left (abs_le.mp hu).1 hp'.le
  have hh := mul_le_mul hgap hy (by positivity) (by linarith : 0 ≤ 1-r)
  rw [abs_of_nonpos hy',le_sub_iff_add_le]
  apply (mul_le_mul_iff_right₀ hs).mp
  rw [mul_add, mul_div_cancel₀ _ hs.ne', hr, mul_assoc c, mul_left_comm c r,
    mul_div_cancel₀ _ hc.ne', ← hr]
  linarith

def fixedVelocity (hg : 1 < γ) (b q v S : ℝ) :=
  v - (exp (fixedLogP hg b q S) - exp q) / chi γ b

/-- Trace sign on Γ (p. 8) under explicit normalized smallness conditions.
Here S is the transmitted entropy, u and z are the derivatives of the two
incoming acoustic coordinates, and w is the derivative of S. -/
theorem fixed_trace_sign (hg : 1 < γ) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/4)
    {q v S : ℝ → ℝ} {x u z w : ℝ} (hq : HasDerivAt q u x)
    (hv : HasDerivAt v z x) (hs : HasDerivAt S w x) (hw : w ≤ 0)
    (hu : |u| ≤ beta γ/160*b*(-w)) (hz : |z| ≤ beta γ/160*b*(-w))
    (hp : 1/2 ≤ exp (q x))
    (hd : fixedStrength hg b (q x) (S x) ∈ Icc (b/2) (2*b)) :
    let Q := fun y => fixedLogP hg b (q y) (S y)
    let P := fun y => exp (Q y)
    let V := fun y => fixedVelocity hg b (q y) (v y) (S y)
    exp (Q x)*(beta γ/2*(-w)) ≤ -deriv P x ∧
      -deriv P x ≤ exp (Q x)*(2*(-w)) ∧
      |deriv P x| / acousticC γ (Q x) (S x) ≤ deriv V x := by
  let d := fixedStrength hg b (q x) (S x)
  have hd' : 0 < d := lt_of_lt_of_le (by positivity) hd.1
  have hd'' : d ≤ 1 := hd.2.trans (by linarith)
  have hB := beta_pos hg
  have hu' := hu.trans (mul_le_mul_of_nonneg_right
    (show beta γ/160*b ≤ beta γ by nlinarith) (neg_nonneg.mpr hw))
  obtain ⟨hlo,hhi⟩ := transmission_slope hg d hw hu'
  have hQ := fixedLogP_along hg b hq hs
  have hP := hQ.exp
  have hV := hv.sub ((hP.sub hq.exp).div_const (chi γ b))
  have hpr : exp (q x) ≤ exp (fixedLogP hg b (q x) (S x)) :=
    Real.exp_le_exp.mpr (le_add_of_nonneg_right hd'.le)
  have h1 := mul_le_mul_of_nonneg_left hlo (exp_pos (fixedLogP hg b (q x) (S x))).le
  have h2 := mul_le_mul_of_nonneg_left hhi (exp_pos (fixedLogP hg b (q x) (S x))).le
  rw [mul_neg (exp _)] at h1 h2
  have he := (fixedStrength_iff hg b (q x) (S x) d).mpr rfl
  have hg' : b/16 ≤ 1-chi γ (-d) :=
    le_trans (by linarith [show b/2 ≤ d from hd.1]) (transmitted_gap hg hd' hd'')
  refine ⟨?_,?_,?_⟩
  · rw [hP.deriv]
    exact h1
  · rw [hP.deriv]
    exact h2
  · rw [hP.deriv]
    refine le_trans ?_ hV.deriv.symm.le
    exact transmission_velocity hb (acousticC_pos hg _ _) (chi_pos hg b) (chi_two hg hb hb')
      he.symm hg' hp hpr (neg_nonneg.mpr hw) hB.le hu hz h1

end Glass
