import SignedWave12
import Paper.Sections.FieldSmooth

/-! Smooth coefficients of the velocity jumps in the signed connecting
fan, including at zero strength. They are positive for both acoustic
families and vanish identically for a contact. -/
noncomputable section
open Set Real
namespace Glass.MixedGrid12
open Interaction12
abbrev Triple := ℝ × ℝ × ℝ

def entry (q : Triple) (i : Fin 3) : ℝ :=
  if i = 0 then q.1 else if i = 1 then q.2.1 else q.2.2

def source (γ : ℝ) (p q : Triple) (i : Fin 3) :=
  if i = 0 then p else
    let p' := signedWave γ 0 q.1 p
    if i = 1 then p' else signedWave γ 1 q.2.1 p'

def basePoint (γ : ℝ) (p q : Triple) (i : Fin 3) :=
  if i = 2 then signedFan γ p q else p

def velCoeff (γ : ℝ) (p q : Triple) (i : Fin 3) :=
  if i = 1 then 0 else
    let z := basePoint γ p q i
    (exp z.1 / acousticC γ z.1 z.2.2) * (exprelG (-entry q i) / chi γ (-entry q i))

theorem entry_le (q : Triple) (i : Fin 3) : |entry q i| ≤ ‖q‖ := by
  fin_cases i <;> simp [entry,Prod.norm_def,Real.norm_eq_abs]

theorem entry_reg (i : Fin 3) :
    ContDiff ℝ 2 (fun z : Triple × Triple => entry z.2 i) := by
  fin_cases i <;> simp [entry] <;> fun_prop

theorem basePoint_reg {γ : ℝ} (hg : 1 < γ) (i : Fin 3) :
    ContDiff ℝ 2 (fun z : Triple × Triple => basePoint γ z.1 z.2 i) := by
  unfold basePoint
  by_cases h : i = 2
  · simp only [h,ite_true]
    exact signedFan_reg hg
  simp only [h,ite_false]
  exact contDiff_fst

theorem chi_reg {γ : ℝ} (hg : 1 < γ) : ContDiff ℝ 2 (chi γ) := by
  have h : ContDiff ℝ 2 (fun x : ℝ => alpha γ+(1-alpha γ)*exp x) := by fun_prop
  refine h.sqrt (fun x => ?_)
  rw [← chi_sq hg]
  exact (pow_pos (chi_pos hg x) _).ne'

theorem velCoeff_reg {γ : ℝ} (hg : 1 < γ) (i : Fin 3) :
    ContDiff ℝ 2 (fun z : Triple × Triple => velCoeff γ z.1 z.2 i) := by
  by_cases hi : i = 1
  · simp only [velCoeff,hi,ite_true]
    exact contDiff_const
  simp only [velCoeff,hi,ite_false]
  have hp := basePoint_reg hg i
  have hr : ContDiff ℝ 2 (fun z : Triple => exp z.1 / acousticC γ z.1 z.2.2) := by
    simp only [pressure_div_c hg,gasH]
    fun_prop
  have hx : ContDiff ℝ 2 exprelG := exprelG_smooth.of_le (by decide)
  have he := (entry_reg i).neg
  exact (hr.comp hp).mul ((hx.comp he).div ((chi_reg hg).comp he) (fun _ => (chi_pos hg _).ne'))

theorem velCoeff_pos {γ : ℝ} (hg : 1 < γ) (p q : Triple) {i : Fin 3} (hi : i ≠ 1) :
    0 < velCoeff γ p q i := by
  simp only [velCoeff,hi,ite_false]
  exact mul_pos (div_pos (exp_pos _) (acousticC_pos hg _ _))
    (div_pos (exprelG_pos _) (chi_pos hg _))

theorem signedPsi_factor (γ x : ℝ) :
    signedPsi γ (-x) = -x * (exprelG (-x) / chi γ (-x)) := by
  by_cases h : x = 0
  · simp [h,signedPsi]
  rw [signedPsi,exprelG,dslope_of_ne _ (neg_ne_zero.mpr h),slope_def_field,
    exp_zero,sub_zero,← mul_div_assoc,mul_div_cancel₀ _ (neg_ne_zero.mpr h)]

theorem velCoeff_jump (γ : ℝ) (p q : Triple) (i : Fin 3) :
    (signedWave γ i (entry q i) (source γ p q i)).2.1 - (source γ p q i).2.1 =
      entry q i * velCoeff γ p q i := by
  fin_cases i <;> simp [entry,source,velCoeff,basePoint,signedFan,signedWave,signedPsi_factor]
  all_goals ring

end Glass.MixedGrid12

