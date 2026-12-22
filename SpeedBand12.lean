import Bands12
import Paper.Sections.Speed
import Paper.Sections.EndpointSpeed

/-! The speeds in (5.4). The ahead trace, the strength of the main
shock and the state anywhere in its rear strip may be chosen separately.
The quadratic term in the rear estimate is retained until the last step. -/
open Real Set MeasureTheory Filter
namespace Glass.New12
variable {γ b q S m r v : ℝ}

private theorem sound_linear (hg : 1 < γ) {a : ℝ}
    (hq : |q-a| ≤ r) (hS : |S-entropy γ (reference γ)| ≤ r) :
    |log (acousticC γ q S) - (1-alpha γ)*a| ≤ 2*r := by
  have hp : pressure γ (reference γ) = 1 :=
    pressure_conserved hg (w := triple γ 0 1) (one_pos.trans hg)
  have hr := acousticC_reference hg
  rw [hp,log_one] at hr
  have he : log (acousticC γ q S) - (1-alpha γ)*a =
      (1-alpha γ)*(q-a) - beta γ*(S-entropy γ (reference γ)) := by
    have h₀ := congrArg log hr
    have hγ := sqrt_pos.mpr (zero_lt_one.trans hg)
    rw [acousticC,cOut,log_mul hγ.ne' (exp_pos _).ne',log_exp,log_one] at h₀
    rw [acousticC,cOut,log_mul hγ.ne' (exp_pos _).ne',log_exp,beta]
    simp only [div_eq_mul_inv] at h₀ ⊢
    linarith only [h₀]
  have ha : 0 < 1-alpha γ := by linarith [(alpha_bounds hg).2]
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos (beta_pos hg),two_mul]
  have hu := (alpha_bounds hg).1
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hq)
    ((mul_le_of_le_one_left (abs_nonneg _) (by linarith [alpha_add_beta hg])).trans hS)

private theorem log_chi_lip (hg : 1 < γ) (m b : ℝ) :
    |log (chi γ m) - log (chi γ b)| ≤ 1/2*|m-b| := by
  have hd := (logChi_smooth hg).differentiable (by simp)
  have hb (x : ℝ) : ‖deriv (fun t => log (chi γ t)) x‖ ≤ 1/2 := by
    rw [Real.norm_eq_abs,abs_of_pos (logChi_bounds hg x).1]
    exact (logChi_bounds hg x).2.le
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hd x) (fun x _ => hb x) (mem_univ b) (mem_univ m)

private theorem unlog {x y d : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hl : log y ≤ 1/8) (hd : d ≤ 1/4) (h : |log x-log y| ≤ d) :
    |x-y| ≤ 2*d := by
  have cap (z : ℝ) (hz : 0 < z) (hlog : log z ≤ 1/2) : z ≤ 2 := by
    have hi := log_le_sub_one_of_pos (inv_pos.mpr hz)
    rw [log_inv,← one_div] at hi
    have hh : 1/2 ≤ 1/z := by linarith only [hi,hlog]
    linarith only [(le_div_iff₀ hz).mp hh]
  have hx' := cap x hx (by linarith only [hl,hd,(abs_le.mp h).2])
  have hy' := cap y hy (by linarith only [hl])
  have aux (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : a ≤ 2)
      (hh : -d ≤ log b - log a) : a-b ≤ 2*d := by
    have hi := log_le_sub_one_of_pos (div_pos hb ha)
    rw [log_div hb.ne' ha.ne'] at hi
    have he : 1-d ≤ b/a := by linarith only [hi,hh]
    linarith only [(le_div_iff₀ ha).mp he,
      mul_le_mul_of_nonneg_right hc ((abs_nonneg _).trans h)]
  exact abs_le.mpr ⟨by linarith only [aux y x hy hx hy' (abs_le.mp h).1],
    aux x y hx hy hx' (by linarith only [(abs_le.mp h).2])⟩

private theorem chi_log_upper (hg : 1 < γ) (hb : 0 ≤ b) :
    log (chi γ b) ≤ b/2 := by
  simpa [kick] using (kick_bounds hg (σ := 1) (Or.inl rfl) hb).2

/-- Rankine-Hugoniot speed with a possible front-tracking perturbation.
The bound on m-b also follows by subtracting the two pressure traces. -/
theorem front_speed_error (hg : 1 < γ) (hb : b ∈ Icc (0:ℝ) (1/8)) (hr : r ≤ 1/16)
    (hq : |q| ≤ r) (hS : |S-entropy γ (reference γ)| ≤ r)
    (hm : |m-b| ≤ 2*r) (hv : |v-acousticC γ q S*chi γ m| ≤ r) :
    |v - chi γ b| ≤ 7*r := by
  have ha := sound_linear (q := q) (a := 0) hg (by simpa using hq) hS
  rw [mul_zero,sub_zero] at ha
  have hc := log_chi_lip hg m b
  have hl : |log (acousticC γ q S * chi γ m) - log (chi γ b)| ≤ 3*r := by
    rw [log_mul (acousticC_pos hg _ _).ne' (chi_pos hg _).ne',add_sub_assoc]
    exact (abs_add_le _ _).trans (by linarith only [ha,hc,hm])
  have hd := unlog (mul_pos (acousticC_pos hg _ _) (chi_pos hg _)) (chi_pos hg b)
    (by linarith only [chi_log_upper hg hb.1,hb.2]) (by linarith only [hr] : 3*r ≤ 1/4) hl
  exact (abs_sub_le v (acousticC γ q S * chi γ m) _).trans (by linarith only [hv,hd])

/-- The state may lie anywhere behind the shock, including across
trailers. It need not be the outgoing trace of the main shock. -/
theorem rear_speed_error (hg : 1 < γ) (hb : b ∈ Icc (0:ℝ) (1/8)) (hr : r ≤ 1/16)
    (hq : |q-b| ≤ r) (hS : |S-entropy γ (reference γ)| ≤ r) :
    |acousticC γ q S - chi γ (2*b)| ≤ 4*r + b^2 := by
  have ha := sound_linear hg hq hS
  have h₂ : 0 ≤ 2*b := by linarith only [hb.1]
  have hk := kick_quadratic hg (σ := 1) (Or.inl rfl) h₂
  simp only [kick,one_mul] at hk
  have hl : |log (acousticC γ q S) - log (chi γ (2*b))| ≤ 2*r + b^2/2 := by
    refine (abs_sub_le _ ((1-alpha γ)*b) _).trans (add_le_add ha ?_)
    rw [abs_sub_comm,show (1-alpha γ)*b = (1-alpha γ)/2*(2*b) by ring]
    linarith only [hk]
  have hsmall : 2*r + b^2/2 ≤ 1/4 := by nlinarith only [hr,hb.1,hb.2]
  have hd := unlog (acousticC_pos hg q S) (chi_pos hg (2*b))
    (by linarith only [chi_log_upper hg h₂,hb.2]) hsmall hl
  linarith only [hd]

/-- Explicit O(√c b) in (5.4), including the regime b ≤ K√c
which absorbs the Taylor remainder. -/
theorem train_speed_errors (hg : 1 < γ) {c K Q U : ℝ}
    (hb : 0 < b) (hbc : b ≤ K*√c) (hsmall : K*√c ≤ 1/256)
    (hq : |q| ≤ K*√c*b) (hS : |S-entropy γ (reference γ)| ≤ K*√c*b)
    (hm : |m-b| ≤ 2*(K*√c*b)) (hv : |v-acousticC γ q S*chi γ m| ≤ K*√c*b)
    (hQ : |Q-b| ≤ K*√c*b) (hU : |U-entropy γ (reference γ)| ≤ K*√c*b) :
    |v - chi γ b| ≤ 7*(K*√c*b) ∧
      |acousticC γ Q U - chi γ (2*b)| ≤ 5*(K*√c*b) := by
  have hb' : b ∈ Icc (0:ℝ) (1/8) := ⟨hb.le,by linarith only [hbc,hsmall]⟩
  have hr : K*√c*b ≤ 1/16 := by
    linarith only [mul_le_mul_of_nonneg_right hsmall hb.le,hb'.2]
  refine ⟨front_speed_error hg hb' hr hq hS hm hv,?_⟩
  exact (rear_speed_error hg hb' hr hQ hU).trans
    (by linarith only [mul_le_mul_of_nonneg_right hbc hb.le])

open scoped NNReal

/-- The strength error needs no independent estimate when both traces
are available and m is the log-pressure jump of the 3-shock. -/
theorem main_strength_error {Q : ℝ} (hq : |q| ≤ r) (hQ : |Q-b| ≤ r)
    (hm : m = Q-q) : |m-b| ≤ 2*r := by
  rw [hm,show Q-q-b = Q-b-q by ring,two_mul]
  exact (abs_sub _ _).trans (add_le_add hQ hq)

/-- The two hypotheses on speed in the launch construction follow from
the trace bounds at a.e. time and the rear bounds on a.e. spatial slice.
No speed law is imposed at interaction times. -/
theorem launch_speed_bands (hg : 1 < γ) (hb : 0 < b)
    (hbr : b^2 ≤ r) (hr : r ≤ b/256)
    {T W : ℝ} {X : ℝ → ℝ} {C : ℝ → ℝ → ℝ} {L : ℝ≥0}
    (hX : LipschitzOnWith L X (Icc 0 T))
    (hf : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∃ v q S m : ℝ,
      HasDerivAt X v t ∧ |q| ≤ r ∧ |S-entropy γ (reference γ)| ≤ r ∧
      |m-b| ≤ 2*r ∧ |v-acousticC γ q S*chi γ m| ≤ r)
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u, X t-u ∈ Ioo 0 W → ∃ q S : ℝ,
      |q-b| ≤ r ∧ |S-entropy γ (reference γ)| ≤ r ∧ C t u = acousticC γ q S) :
    Marker12.Speed T (chi γ b - b/32) (chi γ b + b/32) X ∧
      ∀ t ∈ Icc 0 T, ∀ᵐ u, X t-u ∈ Ioo 0 W → |C t u - chi γ (2*b)| ≤ b/32 := by
  have hb' : b ∈ Icc (0:ℝ) (1/8) := ⟨hb.le,by linarith only [hbr,hr,sq_nonneg (b-1/16)]⟩
  have hr' : r ≤ 1/16 := by linarith only [hb'.2,hr]
  constructor
  · have hv : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∃ v : ℝ,
        HasDerivAt X v t ∧ |v-chi γ b| ≤ b/32 := by
      filter_upwards [hf] with t ht
      obtain ⟨v,q,S,m,hd,hq,hS,hm,he⟩ := ht
      exact ⟨v,hd,(front_speed_error hg hb' hr' hq hS hm he).trans
        (by linarith only [hr,hb])⟩
    intro s hs t ht hst
    have h₀ := (LipschitzWith.const (0:ℝ) (α := ℝ)).lipschitzOnWith (s := Icc 0 T)
    have hl := secant_of_ae_speed (g := chi γ b - b/32) hX h₀ (by
      filter_upwards [hv] with u hu
      obtain ⟨v,hd,he⟩ := hu
      exact ⟨v,0,hd,hasDerivAt_const _ _,by linarith only [(abs_le.mp he).1]⟩) s hs t ht hst
    have hu := secant_of_ae_speed (g := -(chi γ b + b/32)) h₀ hX (by
      filter_upwards [hv] with u hu
      obtain ⟨v,hd,he⟩ := hu
      exact ⟨0,v,hasDerivAt_const _ _,hd,by linarith only [(abs_le.mp he).2]⟩) s hs t ht hst
    exact ⟨by simpa using hl,by linarith only [hu]⟩
  · intro t ht
    filter_upwards [hs t ht] with u hu hmem
    obtain ⟨q,S,hq,hS,he⟩ := hu hmem
    rw [he]
    exact (rear_speed_error hg hb' hr' hq hS).trans (by linarith only [hr,hbr,hb])

/-- Pointwise convergence of the main path suffices to retain its
secant bounds. This does not require convergence of the path velocities. -/
theorem launch_speed_limit {T l p : ℝ} {X : ℕ → ℝ → ℝ} {Y : ℝ → ℝ}
    (h : ∀ n, Marker12.Speed T l p (X n))
    (hy : ∀ t ∈ Icc 0 T, Tendsto (fun n => X n t) atTop (nhds (Y t))) :
    Marker12.Speed T l p Y := by
  intro s hs t ht hst
  have hd := (hy t ht).sub (hy s hs)
  exact ⟨ge_of_tendsto hd (Eventually.of_forall fun n => (h n s hs t ht hst).1),
    le_of_tendsto hd (Eventually.of_forall fun n => (h n s hs t ht hst).2)⟩

end Glass.New12

