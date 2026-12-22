import Paper.Sections.InterpError
import Paper.Sections.Inverse
import Next.TiltInitial
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Equations (6.9)–(6.10). The same smooth step primitive acts on
outgoing pressure, velocity and entropy. The pressure is averaged
before taking its logarithm. -/
open Real Set Finset
open scoped ContDiff ENNReal
noncomputable section
namespace Glass.New12

variable {γ b c : ℝ} {n : ℕ}

private theorem log_sound (hg : 1 < γ) (q s : ℝ) :
    log (acousticC γ q s) = log (√γ) + (1-alpha γ)*q - beta γ*s := by
  rw [acousticC,cOut,zero_add,log_mul (sqrt_pos.mpr (zero_lt_one.trans hg)).ne'
    (exp_pos _).ne',log_exp,beta,one_div,inv_mul_eq_div]
  ring

private theorem log_chi_secant (hg : 1 < γ) (x y : ℝ) :
    ∃ k ∈ Icc (0:ℝ) (1/2), log (chi γ x) - log (chi γ y) = k*(x-y) := by
  have H (u v : ℝ) (hu : v < u) :
      ∃ k ∈ Icc (0:ℝ) (1/2), log (chi γ u) - log (chi γ v) = k*(u-v) := by
    have hf := (logChi_smooth hg).differentiable (by simp)
    obtain ⟨t,_,ht⟩ := exists_deriv_eq_slope _ hu hf.continuous.continuousOn hf.differentiableOn
    refine ⟨_,⟨(logChi_bounds hg t).1.le,(logChi_bounds hg t).2.le⟩,?_⟩
    exact ((eq_div_iff (sub_pos.mpr hu).ne').mp ht).symm
  rcases lt_trichotomy y x with h|h|h
  · exact H _ _ h
  · subst y
    exact ⟨0,by constructor <;> norm_num,by ring⟩
  · obtain ⟨k,hk,he⟩ := H _ _ h
    exact ⟨k,hk,by linarith⟩

private theorem pressure_secant {x y : ℝ} :
    exp y * (x-y) ≤ exp x - exp y := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (x-y)) (exp_pos y).le
  rw [← exp_add,add_sub_cancel] at h
  linarith

private theorem pressure_modulus {x y : ℝ} (hx : exp x ≤ 2) (hy : exp y ≤ 2) :
    |exp x-exp y| ≤ 2*|x-y| := by
  have H (u v : ℝ) (hu : exp u ≤ 2) : exp u - exp v ≤ 2*|u-v| := by
    have h := (mul_le_mul_of_nonneg_left (le_abs_self (u-v)) (exp_pos u).le).trans
      (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
    linarith [pressure_secant (x := v) (y := u)]
  have h := H y x hy
  rw [abs_sub_comm y] at h
  exact abs_le.mpr ⟨by linarith,H _ _ hx⟩

private theorem shock_band (hg : 1 < γ) (hb : 0 < b) (hu : b ≤ 1/4) :
    1 ≤ chi γ b ∧ chi γ b ≤ 2 := by
  have h := chi_pos hg b
  have hm : exp b ≤ 2 := by
    have he : exp b * exp (-b) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    nlinarith [mul_nonneg (exp_pos b).le
      (show 0 ≤ exp (-b)-1/2 by linarith [Real.add_one_le_exp (-b)])]
  obtain ⟨ha,ha'⟩ := alpha_bounds hg
  have hx := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hb.le)
  constructor
  · nlinarith [chi_sq hg b,mul_nonneg (show 0 ≤ 1-alpha γ by linarith) hx]
  · nlinarith [chi_sq hg b,mul_nonneg ha.le hx]

/-- Secant form of the jump relation, valid also at zero entropy drop.
q,r are incoming log pressures, Q,R outgoing, and s,t outgoing entropies. -/
theorem jump_pressure (hg : 1 < γ) {q r Q R s t : ℝ}
    (hl : acousticC γ Q s * chi γ (q-Q) = chi γ b)
    (hr : acousticC γ R t * chi γ (r-R) = chi γ b)
    (hs : t ≤ s) (hq : |q-r| ≤ beta γ*(s-t))
    (hQ : exp Q ≤ 2) (hR : 1/2 ≤ exp R) :
    beta γ/4*(s-t) ≤ exp Q-exp R ∧ exp Q-exp R ≤ 4*(s-t) := by
  have he := congrArg Real.log (hl.trans hr.symm)
  rw [log_mul (acousticC_pos hg _ _).ne' (chi_pos hg _).ne',
    log_mul (acousticC_pos hg _ _).ne' (chi_pos hg _).ne',log_sound hg,log_sound hg] at he
  obtain ⟨k,hk,he'⟩ := log_chi_secant hg (q-Q) (r-R)
  have hB := beta_pos hg
  have hD := sub_nonneg.mpr hs
  have ha := (alpha_bounds hg).1
  have hz : (1-alpha γ-k)*(Q-R) = beta γ*(s-t) - k*(q-r) := by linarith
  have hy : beta γ ≤ 1-alpha γ-k := by linarith [hk.2,alpha_add_beta hg]
  have hN : |k*(q-r)| ≤ 1/2*(beta γ*(s-t)) := by
    rw [abs_mul,abs_of_nonneg hk.1]
    exact mul_le_mul hk.2 hq (abs_nonneg _) (by norm_num)
  have hm := abs_le.mp hN
  have hp := hB.trans_le hy
  have h₁ : beta γ/2*(s-t) ≤ Q-R := by
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [hz]
    have h := mul_le_mul_of_nonneg_right (show 1-alpha γ-k ≤ 1 by linarith [hk.1])
      (show 0 ≤ beta γ/2*(s-t) by positivity)
    linarith [hm.2]
  have h₂ : Q-R ≤ 2*(s-t) := by
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [hz]
    linarith [hm.1,mul_le_mul_of_nonneg_right hy (show 0 ≤ 2*(s-t) by positivity),
      mul_nonneg hB.le hD]
  have hqr : 0 ≤ Q-R := le_trans (by positivity) h₁
  exact ⟨by linarith [pressure_secant (x := Q) (y := R),mul_le_mul_of_nonneg_right hR hqr],
    by linarith [pressure_secant (x := R) (y := Q),mul_le_mul_of_nonneg_right hQ hqr]⟩

/-- A single left-travelling shock, with input (q,v) and output
(Q,V,S). Only its pressure band, strength and the two jump relations
are inputs. -/
structure ShockSample (γ b q v Q V S : ℝ) : Prop where
  band : exp Q ∈ Icc (1/2:ℝ) 2
  strength : Q-q ∈ Icc (b/2) (2*b)
  speed : acousticC γ Q S * chi γ (q-Q) = chi γ b
  momentum : V = v - (exp Q-exp q)/chi γ b

theorem ShockSample.of_incident (hg : 1 < γ) {q v s d : ℝ}
    (hp : exp (q+d) ∈ Icc (1/2:ℝ) 2) (hd : d ∈ Icc (b/2) (2*b))
    (hc : acousticC γ q s * chi γ d = chi γ b) :
    ShockSample γ b q v (q+d) (v - (exp (q+d)-exp q)/chi γ b) (s+jump γ d) := by
  refine ⟨hp,by simpa only [add_sub_cancel_left] using hd,?_,rfl⟩
  rw [show q-(q+d) = -d by ring]
  exact (fixedStrength_iff hg _ _ _ _).mpr
    (((incidentEntropy_iff hg _ _ _ _ _).mp ⟨hc,rfl⟩).1)

theorem ShockSample.gap (hg : 1 < γ) (hb : 0 < b) (hu : b ≤ 1/4) {q v Q V S : ℝ}
    (h : ShockSample γ b q v Q V S) :
    chi γ b + b/16 ≤ acousticC γ Q S ∧
    chi γ b ≤ (1-b/16)*acousticC γ Q S := by
  have hd := h.strength
  have hz := transmitted_gap hg (d := Q-q) (by linarith [hd.1]) (by linarith [hd.2])
  rw [neg_sub] at hz
  have hx : chi γ b ≤ (1-b/16)*acousticC γ Q S := by
    rw [← h.speed,mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [hd.1]) (acousticC_pos hg _ _).le
  have hy := (shock_band hg hb hu).1
  have hm : 1 ≤ acousticC γ Q S := by
    nlinarith [mul_nonneg hb.le (acousticC_pos hg Q S).le]
  exact ⟨by nlinarith,hx⟩

structure EdgeSlope (γ b c D P V : ℝ) : Prop where
  drop : 0 ≤ D
  lower : beta γ/4*D ≤ P
  upper : P ≤ 4*D
  defect : |chi γ b*V-P| ≤ 16/beta γ*c*b*P
  margin : (1-b/32)*P ≤ chi γ b*V
  velocity : 0 ≤ V ∧ V ≤ 2*P

theorem ShockSample.edge (hg : 1 < γ) (hb : 0 < b) (hu : b ≤ 1/4)
    (hc : 0 < c) (hc' : c ≤ beta γ/512)
    {q r v w Q R V W s t : ℝ}
    (hl : ShockSample γ b q v Q V s) (hr : ShockSample γ b r w R W t)
    (he : ‖((r,w) : ℝ × ℝ)-(q,v)‖/(c*b) ≤ s-t) :
    EdgeSlope γ b c (s-t) (exp Q-exp R) (W-V) := by
  have hB := beta_pos hg
  have hd := (div_nonneg (norm_nonneg _) (mul_pos hc hb).le).trans he
  have he' := (div_le_iff₀' (mul_pos hc hb)).mp he
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff] at he'
  have hq : |q-r| ≤ beta γ*(s-t) := by
    rw [abs_sub_comm]
    exact he'.1.trans (mul_le_mul_of_nonneg_right
      (by nlinarith : c*b ≤ beta γ) hd)
  obtain ⟨lo,hi⟩ := jump_pressure hg hl.speed hr.speed (sub_nonneg.mp hd) hq hl.band.2 hr.band.1
  have hD : 0 ≤ exp Q-exp R := le_trans (by positivity) lo
  have hp := pressure_modulus (x := r) (y := q)
    ((exp_le_exp.mpr (by linarith [hr.strength.1])).trans hr.band.2)
    ((exp_le_exp.mpr (by linarith [hl.strength.1])).trans hl.band.2)
  obtain ⟨hx,hy⟩ := shock_band hg hb hu
  have hx' := chi_pos hg b
  have hid : chi γ b*(W-V)-(exp Q-exp R) = chi γ b*(w-v)+(exp r-exp q) := by
    rw [hl.momentum,hr.momentum]
    field_simp
    ring
  have herr : |chi γ b*(W-V)-(exp Q-exp R)| ≤ 16/beta γ*c*b*(exp Q-exp R) := by
    rw [hid]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos hx']
    have hv := mul_le_mul hy he'.2 (abs_nonneg _) (by norm_num)
    have h' : 4*(c*b*(s-t)) ≤ 16/beta γ*c*b*(exp Q-exp R) := by
      field_simp
      linarith [mul_le_mul_of_nonneg_left lo (mul_pos hc hb).le]
    linarith [he'.1]
  have hsmall : 16/beta γ*c*b ≤ b/32 := by
    have h : 16/beta γ*c ≤ 1/32 := by field_simp; linarith
    linarith [mul_le_mul_of_nonneg_right h hb.le]
  have H := abs_le.mp (herr.trans (mul_le_mul_of_nonneg_right hsmall hD))
  have hs : (1-b/32)*(exp Q-exp R) ≤ chi γ b*(W-V) := by linarith [H.1]
  have hv : 0 ≤ W-V := nonneg_of_mul_nonneg_right
    ((mul_nonneg (by linarith : 0 ≤ 1-b/32) hD).trans hs) hx'
  refine ⟨hd,lo,hi,herr,hs,hv,?_⟩
  linarith [H.2,mul_le_mul_of_nonneg_right hx hv,
    mul_le_mul_of_nonneg_right (show b/32 ≤ 1 by linarith) hD]

theorem EdgeSlope.velocity_lower (hg : 1 < γ) (hb : 0 < b) (hu : b ≤ 1/4)
    {D P V : ℝ} (h : EdgeSlope γ b c D P V) :
    (1/chi γ b - 16/beta γ*c*b)*P ≤ V := by
  have ha := (abs_le.mp h.defect).1
  have hn : 0 ≤ 16/beta γ*c*b*P := (abs_nonneg _).trans h.defect
  apply (mul_le_mul_iff_right₀ (chi_pos hg b)).mp
  rw [← mul_assoc, mul_sub, mul_one_div_cancel (chi_pos hg b).ne', sub_mul,one_mul,
    mul_assoc]
  linarith [mul_le_mul_of_nonneg_right (shock_band hg hb hu).1 hn]

/-- The interpolant is a convex average. The weights depend only on
the mesh and the evaluation point, not on the data. -/
theorem middle_weights (n : ℕ) (x : ℝ) :
    ∃ w : Fin (n+1) → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ u : CellMeans n, middleInterp u x = ∑ i, w i*u i := by
  let z := fun i : Fin n => meanStep (gapParam i x)
  let a := fun i : Fin (n+1) => if h : 0 < i.val then z ⟨i.val-1,by omega⟩ else 1
  let d := fun i : Fin (n+1) => if h : i.val < n then z ⟨i.val,h⟩ else 0
  let w := fun i => a i-d i
  have hw (i : Fin (n+1)) : 0 ≤ w i := by
    apply sub_nonneg.mpr
    dsimp [d,a]
    split_ifs with h k
    · apply meanStep_mono
      have hle : ((i.val-1:ℕ):ℝ) ≤ (i.val:ℝ) := by exact_mod_cast Nat.sub_le i.val 1
      unfold gapParam
      dsimp only
      linarith
    · exact (meanStep_range _).2
    · exact (meanStep_range _).1
    · exact zero_le_one
  have hu (u : CellMeans n) : middleInterp u x = ∑ i, w i*u i := by
    have h0 : a 0 = 1 := by simp [a]
    have h₁ (i : Fin n) : a i.succ = z i := by simp [a]
    have h₂ (i : Fin n) : d i.castSucc = z i := by simp [d,i.isLt]
    have hlast : d (Fin.last n) = 0 := by simp [d]
    have hsum := Fin.sum_univ_succ (fun i => a i*u i)
    have hsum' := Fin.sum_univ_castSucc (fun i => d i*u i)
    simp only [h0,h₁,one_mul] at hsum
    simp only [hlast,h₂,zero_mul,add_zero] at hsum'
    simp only [w,sub_mul,Finset.sum_sub_distrib,hsum,hsum',middleInterp,meanJumps,
      smul_eq_mul,mul_sub]
    unfold z
    ring
  refine ⟨w,hw,?_,hu⟩
  simpa [middleInterp,meanJumps] using (hu (fun _ => 1)).symm

/-- The same kernel preserves a lower sound-speed barrier, without
a TV loss, by concavity of log pressure. -/
theorem interp_sound (hg : 1 < γ) (Q S : CellMeans n) (x : ℝ) {a : ℝ}
    (h : ∀ i, a ≤ acousticC γ (Q i) (S i)) :
    let P := middleInterp (fun i => exp (Q i)) x
    0 < P ∧ a ≤ acousticC γ (log P) (middleInterp S x) := by
  obtain ⟨w,hw,hs,hf⟩ := middle_weights n x
  let P := middleInterp (fun i => exp (Q i)) x
  have hj : exp (middleInterp Q x) ≤ P := by
    unfold P
    rw [hf,hf]
    simpa only [smul_eq_mul] using convexOn_exp.map_sum_le
      (fun i _ => hw i) hs (fun i _ => mem_univ (Q i))
  have hp := (exp_pos _).trans_le hj
  refine ⟨hp,?_⟩
  by_cases ha : 0 < a
  · apply (log_le_log_iff ha (acousticC_pos hg _ _)).mp
    rw [log_sound hg]
    have he : middleInterp Q x ≤ log P := by simpa only [log_exp] using
      (Real.log_le_log (exp_pos _) hj)
    have hb := mul_le_mul_of_nonneg_left he (by linarith [(alpha_bounds hg).2] : 0 ≤ 1-alpha γ)
    have hl : log a ≤ log (√γ) + (1-alpha γ)*middleInterp Q x - beta γ*middleInterp S x := by
      have hi (i : Fin (n+1)) := Real.log_le_log ha (h i)
      simp_rw [log_sound hg] at hi
      have hh := sum_le_sum (s := Finset.univ) (fun i _ =>
        mul_le_mul_of_nonneg_left (hi i) (hw i))
      simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
        ← Finset.sum_mul,hs,one_mul] at hh
      rw [hf,hf,Finset.mul_sum,Finset.mul_sum]
      simpa only [mul_left_comm (1-alpha γ),mul_left_comm (beta γ)] using hh
    change log a ≤ log (√γ) + (1-alpha γ)*log P - beta γ*middleInterp S x
    linarith only [hl,hb]
  · exact (le_of_not_gt ha).trans (acousticC_pos hg _ _).le

/-- All three derivatives use the very same nonnegative kernel. -/
theorem middle_derivatives (n : ℕ) (x : ℝ) :
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧
      ∀ u : CellMeans n, deriv (middleInterp u) x = ∑ i, w i*adjacent u i := by
  let w := fun i : Fin n => deriv meanStep (gapParam i x)*(2*(n+1:ℝ))
  refine ⟨w,fun i => mul_nonneg (meanStep_bound _).1 (by positivity),?_⟩
  intro u
  have hd (i : Fin n) :
      HasDerivAt (fun y => meanStep (gapParam i y) • meanJumps u i)
        (w i*adjacent u i) x := by
    have hp : HasDerivAt (gapParam i) (2*(n+1:ℝ)) x :=
      (((hasDerivAt_const_mul (n+1:ℝ)).sub_const (i.val:ℝ)).sub_const (3/4)).const_mul 2
    exact (((meanStep_smooth.differentiable (by simp) (gapParam i x)).hasDerivAt.comp x hp
      ).smul_const (meanJumps u i))
  exact ((HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)).const_add (u 0)).deriv

def press (Q : CellMeans n) : CellMeans n := fun i => exp (Q i)

/-- Hypotheses (6.3) and (6.8) in the normalization of the paper.
The input acoustic data are pairs of incoming log pressure and velocity. -/
structure MatchedGrid (γ b c : ℝ) (u : Fin (n+1) → ℝ × ℝ) (Q V S : CellMeans n) : Prop where
  gas : 1 < γ
  strength : 0 < b
  small : b ≤ 1/4
  scale : 0 < c
  smallScale : c ≤ beta γ/512
  sample : ∀ i, ShockSample γ b (u i).1 (u i).2 (Q i) (V i) (S i)
  matchDrop : ∀ i, ‖meanJumps u i‖ / (c*b) ≤ -adjacent S i

namespace MatchedGrid

variable {u : Fin (n+1) → ℝ × ℝ} {Q V S : CellMeans n}
    (h : MatchedGrid γ b c u Q V S)
include h

theorem edge (i : Fin n) :
    EdgeSlope γ b c (-adjacent S i) (-adjacent (press Q) i) (adjacent V i) := by
  have ha : -adjacent S i = S i.castSucc - S i.succ := neg_sub _ _
  have hp : -adjacent (press Q) i = exp (Q i.castSucc) - exp (Q i.succ) := neg_sub _ _
  rw [ha,hp]
  exact ShockSample.edge h.gas h.strength h.small h.scale h.smallScale
    (h.sample i.castSucc) (h.sample i.succ) ((h.matchDrop i).trans_eq ha)

theorem discrete (i : Fin n) :
    beta γ/4*(-adjacent S i) ≤ -adjacent (press Q) i ∧
    -adjacent (press Q) i ≤ 4*(-adjacent S i) ∧
    (1/chi γ b - 16/beta γ*c*b)*|adjacent (press Q) i| ≤ adjacent V i ∧
    |adjacent V i| ≤ 8*|adjacent S i| := by
  have H := h.edge i
  have hB := beta_pos h.gas
  have hs : adjacent S i ≤ 0 := neg_nonneg.mp H.drop
  have hp : adjacent (press Q) i ≤ 0 :=
    neg_nonneg.mp ((mul_nonneg (by positivity) H.drop).trans H.lower)
  rw [abs_of_nonpos hp,abs_of_nonpos hs,abs_of_nonneg H.velocity.1]
  exact ⟨H.lower,H.upper,H.velocity_lower h.gas h.strength h.small,
    by linarith only [H.velocity.2,H.upper]⟩

theorem variation :
    ‖adjacent (press Q)‖ ≤ 4*‖adjacent S‖ ∧ ‖adjacent V‖ ≤ 8*‖adjacent S‖ := by
  simp only [strengths_norm,Finset.mul_sum]
  constructor
  · apply sum_le_sum
    intro i _
    have H := h.edge i
    have hB := beta_pos h.gas
    have hp : adjacent (press Q) i ≤ 0 :=
      neg_nonneg.mp ((mul_nonneg (by positivity) H.drop).trans H.lower)
    rw [abs_of_nonpos hp,abs_of_nonpos (neg_nonneg.mp H.drop)]
    exact H.upper
  · exact sum_le_sum fun i _ => (h.discrete i).2.2.2

theorem smooth_variation (I : Set ℝ) :
    eVariationOn (middleInterp (press Q)) I ≤ ENNReal.ofReal (4*‖adjacent S‖) ∧
    eVariationOn (middleInterp V) I ≤ ENNReal.ofReal (8*‖adjacent S‖) ∧
    eVariationOn (middleInterp S) I ≤ ENNReal.ofReal ‖adjacent S‖ := by
  have H (a : CellMeans n) :
      eVariationOn (middleInterp a) I ≤ ENNReal.ofReal ‖adjacent a‖ := by
    rw [strengths_norm]
    have he := middleInterp_tv a I
    simp only [Real.norm_eq_abs] at he
    exact he
  exact ⟨(H _).trans (ENNReal.ofReal_le_ofReal h.variation.1),
    (H _).trans (ENNReal.ofReal_le_ofReal h.variation.2),H _⟩

theorem derivatives (x : ℝ) :
    deriv (middleInterp S) x ≤ 0 ∧ deriv (middleInterp (press Q)) x ≤ 0 ∧
    (1-b/32)*|deriv (middleInterp (press Q)) x| ≤ chi γ b * deriv (middleInterp V) x := by
  obtain ⟨w,hw,he⟩ := middle_derivatives n x
  have hs : deriv (middleInterp S) x ≤ 0 := by
    rw [he]
    exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i)
      (neg_nonneg.mp (h.edge i).drop)
  have hp : deriv (middleInterp (press Q)) x ≤ 0 := by
    rw [he]
    have hB := beta_pos h.gas
    exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i)
      (neg_nonneg.mp ((mul_nonneg (by positivity) (h.edge i).drop).trans (h.edge i).lower))
  refine ⟨hs,hp,?_⟩
  rw [abs_of_nonpos hp,he,he,← Finset.sum_neg_distrib,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_neg,mul_left_comm (1-b/32),mul_left_comm (chi γ b)]
  exact mul_le_mul_of_nonneg_left (h.edge i).margin (hw i)

theorem smooth_sign (x : ℝ) :
    let P := middleInterp (press Q)
    let C := acousticC γ (log (P x)) (middleInterp S x)
    0 < P x ∧ 1/C < (1-b/32)/chi γ b ∧ chi γ b < C ∧
      |deriv P x|/C ≤ deriv (middleInterp V) x := by
  intro P C
  have hb := h.strength
  have h₁ : 0 < 1-b/16 := by linarith [h.small]
  have hc := acousticC_pos h.gas (log (P x)) (middleInterp S x)
  have hχ := chi_pos h.gas b
  have hl (i) : chi γ b / (1-b/16) ≤ acousticC γ (Q i) (S i) :=
    (div_le_iff₀' h₁).mpr ((h.sample i).gap h.gas hb h.small).2
  obtain ⟨hp,hs⟩ := interp_sound h.gas Q S x hl
  have he : chi γ b ≤ (1-b/16)*C := (div_le_iff₀' h₁).mp hs
  have hc' : 0 < C := hc
  have hh : 1/C < (1-b/32)/chi γ b := by
    rw [div_lt_div_iff₀ hc' hχ]
    nlinarith only [he,mul_pos hb hc']
  have hx : chi γ b < C := by nlinarith only [he,mul_pos hb hc']
  refine ⟨hp,hh,hx,?_⟩
  rw [div_eq_mul_one_div]
  refine (mul_le_mul_of_nonneg_left hh.le (abs_nonneg _)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀' hχ,mul_comm]
  exact (h.derivatives x).2.2

theorem entropy_antitone : Antitone (middleInterp S) :=
  antitone_of_deriv_nonpos ((middleInterp_smooth S).differentiable (by simp))
    (fun x => (h.derivatives x).1)

theorem smooth_log : ContDiff ℝ ∞ (fun x => log (middleInterp (press Q) x)) :=
  (middleInterp_smooth _).log fun x => (h.smooth_sign x).1.ne'

/-- Equation (6.10) on the actual trace. Only differentiability, the
two acoustic equations on the line and agreement with the smooth data
are used. No assertion about existence off that line is assumed. -/
theorem trace_sign {Γ : ℝ → ℝ} {q v : ℝ × ℝ → ℝ}
    {x ε : ℝ} (hΓ : HasDerivAt Γ (-1/chi γ b) x)
    (hε : ε = -1 ∨ ε = 1)
    (he : Tilt.AcousticAt γ q v (middleInterp S) (x,Γ x))
    (hq : ∀ y, exp (q (Γ y,y)) = middleInterp (press Q) y)
    (hv : ∀ y, v (Γ y,y) = middleInterp V y) :
    let C := acousticC γ (q (Γ x,x)) (middleInterp S x)
    let l := ε/C
    let g := -deriv (fun t => v (t,x)) (Γ x) - l*deriv (fun t => exp (q (t,x))) (Γ x)
    (l-deriv Γ x)*g = deriv (middleInterp V) x + l*deriv (middleInterp (press Q)) x ∧
      0 ≤ deriv (middleInterp V) x + l*deriv (middleInterp (press Q)) x ∧ 0 ≤ g := by
  intro C l g
  have hh := h.smooth_sign x
  have heq : log (middleInterp (press Q) x) = q (Γ x,x) := by rw [← hq x,log_exp]
  dsimp only at hh
  rw [heq] at hh
  have hp : DifferentiableAt ℝ (fun z => exp (q z)) (Γ x,x) := he.1.exp
  have hP := trace_derivative hΓ hp
  have hV := trace_derivative hΓ he.2.1
  rw [funext hq] at hP
  rw [funext hv] at hV
  obtain ⟨h₁,h₂,h₃⟩ := trace_time_sign (chi_pos h.gas b) hh.2.2.1 hP hV
    he.2.2.2.1 he.2.2.2.2 hh.2.2.2 hε
  change (-1/chi γ b - ε/C)*_ = _ at h₁
  have hgg : g = -(deriv (fun t => v (t,x)) (Γ x) +
      ε*deriv (fun t => exp (q (t,x))) (Γ x)/C) := by unfold g l; ring
  have hl : l*deriv (middleInterp (press Q)) x = ε*deriv (middleInterp (press Q)) x/C := by
    unfold l
    ring
  rw [hl,hgg,hΓ.deriv]
  exact ⟨by rw [mul_neg,← neg_mul,neg_sub]; exact h₁,h₂,neg_nonneg.mpr h₃⟩

end MatchedGrid
end Glass.New12

#print axioms Glass.New12.jump_pressure
#print axioms Glass.New12.ShockSample.edge
#print axioms Glass.New12.interp_sound
#print axioms Glass.New12.MatchedGrid.discrete
#print axioms Glass.New12.MatchedGrid.smooth_variation
#print axioms Glass.New12.MatchedGrid.smooth_sign
#print axioms Glass.New12.MatchedGrid.trace_sign

namespace Glass.New12

variable {γ b c : ℝ} {n : ℕ}

/-- The pressure band used above follows already from the normalized
small incoming logarithm and the incident strength estimate. -/
theorem MatchedGrid.of_incident (hg : 1 < γ) (hb : 0 < b) (hu : b ≤ 1/8)
    (hc : 0 < c) (hc' : c ≤ beta γ/512)
    (u : Fin (n+1) → ℝ × ℝ) (s d : CellMeans n)
    (hq : ∀ i, |(u i).1| ≤ 1/4)
    (hd : ∀ i, d i ∈ Icc (b/2) (2*b))
    (hχ : ∀ i, acousticC γ (u i).1 (s i) * chi γ (d i) = chi γ b)
    (he : ∀ i, ‖meanJumps u i‖/(c*b) ≤ -adjacent (fun j => s j+jump γ (d j)) i) :
    MatchedGrid γ b c u (fun i => (u i).1+d i)
      (fun i => (u i).2-(exp ((u i).1+d i)-exp (u i).1)/chi γ b)
      (fun i => s i+jump γ (d i)) := by
  refine ⟨hg,hb,by linarith,hc,hc',fun i => ?_,he⟩
  apply ShockSample.of_incident hg _ (hd i) (hχ i)
  let z := (u i).1+d i
  have hz : z ∈ Icc (-1/2:ℝ) (1/2) := by
    unfold z
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hq i)
    obtain ⟨h₃,h₄⟩ := hd i
    constructor <;> linarith
  have hh : exp z*exp (-z) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  have hx : 0 ≤ exp (-z)-1/2 := by linarith [add_one_le_exp (-z),hz.2]
  change exp z ∈ Icc (1/2:ℝ) 2
  constructor
  · linarith [add_one_le_exp z,hz.1]
  · nlinarith [mul_nonneg (exp_pos z).le hx]

/-- The common smoothing kernel is the derivative of a single unit jump,
with material distances measured in cell widths. -/
def cellStep (z : ℝ) := meanStep (1/2+2*z)

theorem cell_kernel :
    ContDiff ℝ ∞ (deriv cellStep) ∧
    (∀ z, 0 ≤ deriv cellStep z) ∧
    tsupport (deriv cellStep) ⊆ Icc (-1/4:ℝ) (1/4) ∧
    (∫ z in (-1/4:ℝ)..(1/4), deriv cellStep z) = 1 ∧
    ∀ z, cellStep z = ∫ y in (-1/4:ℝ)..z, deriv cellStep y := by
  have hs : ContDiff ℝ ∞ cellStep :=
    meanStep_smooth.comp (show ContDiff ℝ ∞ (fun z : ℝ => 1/2+2*z) by fun_prop)
  have hd := (contDiff_infty_iff_deriv.mp hs).2
  have he (x) : deriv cellStep x = deriv meanStep (1/2+2*x)*2 :=
    ((meanStep_smooth.differentiable (by simp) (1/2+2*x)).hasDerivAt.comp x
      ((hasDerivAt_const_mul 2).const_add (1/2))).deriv
  have hi (z : ℝ) : cellStep z = ∫ y in (-1/4:ℝ)..z, deriv cellStep y := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => (hs.differentiable (by simp) y).hasDerivAt)
      (hd.continuous.intervalIntegrable _ _)]
    have h₀ : cellStep (-1/4) = 0 := meanStep_left (by norm_num)
    rw [h₀,sub_zero]
  refine ⟨hd,fun z => (he z).symm ▸ mul_nonneg (meanStep_bound _).1 (by norm_num),
    ?_,?_,hi⟩
  · apply closure_minimal _ isClosed_Icc
    intro z hz
    change deriv cellStep z ≠ 0 at hz
    rw [he,meanStep_deriv] at hz
    constructor
    · by_contra! h
      apply hz
      rw [smoothTransition.zero_of_nonpos (by linarith),
        smoothTransition.zero_of_nonpos (by linarith)]
      ring
    · by_contra! h
      apply hz
      rw [smoothTransition.one_of_one_le (by linarith),
        smoothTransition.one_of_one_le (by linarith)]
      ring
  · rw [← hi]
    exact meanStep_right (by norm_num)

theorem cell_smoothing (u : CellMeans n) (x : ℝ) :
    middleInterp u x = u 0 + ∑ i : Fin n,
      cellStep ((n+1:ℝ)*x - (i.val+1:ℝ))*adjacent u i := by
  rw [middleInterp]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [cellStep,show 1/2+2*((n+1:ℝ)*x-(i.val+1:ℝ)) = gapParam i x by unfold gapParam; ring]
  rfl

theorem smoothed_means (hn : 0 < n) (a : CellMeans n) :
    midSamples n (middleInterp a) = a := by
  funext i
  exact middleInterp_mean (by omega) a i

end Glass.New12

#print axioms Glass.New12.MatchedGrid.of_incident
#print axioms Glass.New12.cell_kernel
#print axioms Glass.New12.cell_smoothing
#print axioms Glass.New12.smoothed_means
