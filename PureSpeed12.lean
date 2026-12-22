import SignedWave12
import Paper.Sections.FieldSmooth

/-! Positive continuous secant coefficient for the speed of both
signed shock families. In particular this formula remains exact
when the old connecting wave coincides with the crossed shock. -/
noncomputable section
open Set Real
namespace Glass.MixedGrid12
open Interaction12

def chiSec (γ x y : ℝ) :=
  (1-alpha γ)*exp y*exprelG (x-y)/(chi γ x+chi γ y)

theorem exprelG_id (x : ℝ) : x*exprelG x = exp x - 1 := by
  by_cases h : x = 0
  · simp [h]
  rw [exprelG,dslope_of_ne _ h,slope_def_field,exp_zero,sub_zero,mul_div_cancel₀ _ h]

theorem chiSec_pos {γ : ℝ} (hg : 1 < γ) (x y : ℝ) : 0 < chiSec γ x y :=
  div_pos (mul_pos (mul_pos (by linarith [(alpha_bounds hg).2]) (exp_pos _))
    (exprelG_pos _)) (add_pos (chi_pos hg _) (chi_pos hg _))

theorem chiSec_cont {γ : ℝ} (hg : 1 < γ) :
    Continuous (fun z : ℝ × ℝ => chiSec γ z.1 z.2) := by
  have hh : Continuous (chi γ) := by unfold chi; fun_prop
  have he := exprelG_smooth.continuous
  unfold chiSec
  exact Continuous.div (by fun_prop) (by fun_prop)
    (fun _ => (add_pos (chi_pos hg _) (chi_pos hg _)).ne')

theorem chiSec_id {γ : ℝ} (hg : 1 < γ) (x y : ℝ) :
    chi γ x - chi γ y = (x-y)*chiSec γ x y := by
  have he : exp y * exp (x-y) = exp x := by rw [← exp_add]; congr 1; ring
  unfold chiSec
  rw [← mul_div_assoc]
  apply (eq_div_iff (add_pos (chi_pos hg _) (chi_pos hg _)).ne').mpr
  linear_combination chi_sq hg x - chi_sq hg y -
    (1-alpha γ)*exp y * exprelG_id (x-y) - (1-alpha γ)*he

theorem speed_jump_id {γ : ℝ} (hg : 1 < γ) (q S d : ℝ) :
    acousticC γ q S * chi γ d =
      acousticC γ (q+d) (S+jump γ d) * chi γ (-d) := by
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

def pureSpeed (γ : ℝ) (i : Fin 3) (p : ℝ × ℝ × ℝ) (x : ℝ) :=
  let c := acousticC γ p.1 p.2.2
  if i = 0 then -(c*chi γ (-x)) else if i = 1 then 0 else c*chi γ x

theorem pureSpeed_reverse {γ : ℝ} (hg : 1 < γ) (i : Fin 3) (p : ℝ × ℝ × ℝ) (x : ℝ) :
    pureSpeed γ i (signedWave γ i x p) (-x) = pureSpeed γ i p x := by
  fin_cases i
  · have h := speed_jump_id hg p.1 p.2.2 (-x)
    simp only [neg_neg,← sub_eq_add_neg] at h
    simp [pureSpeed,signedWave,h]
  · simp [pureSpeed]
  · have h := speed_jump_id hg p.1 p.2.2 x
    simp [pureSpeed,signedWave,jump_neg hg,h]

def pureCoeff (γ : ℝ) (i : Fin 3) (p : ℝ × ℝ × ℝ) (x y : ℝ) :=
  acousticC γ p.1 p.2.2 * if i = 0 then chiSec γ (-x) (-y) else chiSec γ x y

theorem pureCoeff_pos {γ : ℝ} (hg : 1 < γ) (i : Fin 3) (p : ℝ × ℝ × ℝ) (x y : ℝ) :
    0 < pureCoeff γ i p x y := by
  apply mul_pos (acousticC_pos hg _ _)
  split <;> exact chiSec_pos hg _ _

theorem pureCoeff_cont {γ : ℝ} (hg : 1 < γ) (i : Fin 3) :
    Continuous (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ) =>
      pureCoeff γ i z.1 z.2.1 z.2.2) := by
  unfold pureCoeff
  apply Continuous.mul
  · unfold acousticC cOut
    fun_prop
  by_cases h : i = 0
  · simp only [h,ite_true]
    exact (chiSec_cont hg).comp (show Continuous
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => (-z.2.1,-z.2.2)) by fun_prop)
  simp only [h,ite_false]
  exact (chiSec_cont hg).comp continuous_snd

theorem pureSpeed_slope {γ : ℝ} (hg : 1 < γ) {i : Fin 3} (hi : i ≠ 1) (p : ℝ × ℝ × ℝ)
    (x y : ℝ) : pureSpeed γ i p x - pureSpeed γ i p y = pureCoeff γ i p x y*(x-y) := by
  by_cases h : i = 0
  · simp only [pureSpeed,pureCoeff,h,ite_true]
    linear_combination -acousticC γ p.1 p.2.2 * chiSec_id hg (-x) (-y)
  simp only [pureSpeed,pureCoeff,h,hi,ite_false]
  linear_combination acousticC γ p.1 p.2.2 * chiSec_id hg x y

end Glass.MixedGrid12

