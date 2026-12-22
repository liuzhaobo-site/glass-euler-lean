import Paper.Sections.Reset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
open Real
namespace Glass.Tilt

/-- Input order is plus, minus. -/
def gapPressure (γ S zp zm : ℝ) :=
  (log ((zp-zm)/2 * (√γ * alpha γ)) - beta γ*S) / alpha γ

def gapSpeed (zp zm : ℝ) := (zp+zm)/2

theorem gapPressure_eq {γ : ℝ} (hg : 1 < γ) {S zp zm : ℝ} (hz : zm < zp) :
    zGap γ (gapPressure γ S zp zm) S = (zp-zm)/2 := by
  have ha := (alpha_bounds hg).1
  have h := zero_lt_one.trans hg
  have h' := sub_pos.mpr hz
  rw [zGap,gasH,gapPressure,mul_div_cancel₀ _ ha.ne',sub_add_cancel,exp_log
    (by positivity),mul_div_cancel_right₀ _ (by positivity)]

theorem gapCoordinates {γ : ℝ} (hg : 1 < γ) {S zp zm : ℝ} (hz : zm < zp) :
    zInvariant γ 1 (gapPressure γ S zp zm) (gapSpeed zp zm) S = zp ∧
    zInvariant γ (-1) (gapPressure γ S zp zm) (gapSpeed zp zm) S = zm := by
  rw [zInvariant_eq hg,zInvariant_eq hg,gapPressure_eq hg hz,gapSpeed]
  constructor <;> ring

theorem gap_inverse {γ : ℝ} (hg : 1 < γ) (q v S : ℝ) :
    let zp := zInvariant γ 1 q v S
    let zm := zInvariant γ (-1) q v S
    zm < zp ∧ gapPressure γ S zp zm = q ∧ gapSpeed zp zm = v := by
  dsimp only
  rw [zInvariant_eq hg,zInvariant_eq hg]
  have hh := zGap_pos hg q S
  have hl : v + -1*zGap γ q S < v + 1*zGap γ q S := by linarith only [hh]
  refine ⟨hl,(zGap_strictMono hg S).injective ?_,by unfold gapSpeed; ring⟩
  change zGap γ _ S = zGap γ q S
  rw [gapPressure_eq hg hl]
  ring

end Glass.Tilt

