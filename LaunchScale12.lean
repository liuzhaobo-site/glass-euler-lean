import TraceFive12
import Launch12
open Real Set
noncomputable section
namespace Glass.TrainMesh12
open New12 Walk12 Walk12.Chain Launch12

theorem launch_scales {D R J : ℝ} (hD : 0 < D) (hR : 0 < R) (hJ : 0 < J) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1/1024 ∧ ∀ {c b : ℝ},
      0 < b → b ≤ c → c ≤ c₀ →
      let r := R*√c*b
      (D+4)*R*√c ≤ 1/256 ∧ 7*r ≤ b/32 ∧
      4*((D+4)*r)+b^2 ≤ b/32 ∧ 2*max (J*c*b) ((D+4)*r) < b ∧
      ∀ n : ℕ, width n b ≤ 1/8 := by
  let Q := 1024*(D+4)*(R+1)*(J+1)
  have hQ : 0 < Q := by unfold Q; positivity
  let c₀ := min (1/1024:ℝ) ((1/Q)^2)
  have hc₀ : 0 < c₀ := by unfold c₀; positivity
  have hc₀' : c₀ ≤ 1/1024 := min_le_left _ _
  refine ⟨c₀,hc₀,hc₀',?_⟩
  intro c b hb hbc hc r
  have hc0 := hb.le.trans hbc
  have hcb : c ≤ 1/1024 := hc.trans (min_le_left _ _)
  have hroot : √c ≤ 1/Q := (Real.sqrt_le_iff).mpr ⟨by positivity,hc.trans (min_le_right _ _)⟩
  have h1 : (D+4)*R*√c ≤ 1/256 := by
    have hh := mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ (D+4)*R)
    apply hh.trans
    rw [mul_one_div]
    apply (div_le_iff₀ hQ).mpr
    unfold Q
    nlinarith only [hD,hR,hJ,mul_pos (by positivity : 0 < (D+4)*(R+1)) hJ]
  have hsmall : (D+4)*r ≤ b/256 := by
    dsimp [r]
    nlinarith only [mul_le_mul_of_nonneg_right h1 hb.le]
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : 0 ≤ D*r := mul_nonneg hD.le hr
  have hb' : b ≤ 1/1024 := hbc.trans hcb
  have hsq : b^2 ≤ b/1024 := by nlinarith only [mul_le_mul_of_nonneg_right hb' hb.le]
  have hjc : J*c ≤ 1/256 := by
    have hrt : √c ≤ 1 := Real.sqrt_le_one.mpr (hcb.trans (by norm_num))
    have hs : c ≤ √c := by nlinarith only [Real.sq_sqrt hc0,Real.sqrt_nonneg c,hrt]
    refine (mul_le_mul_of_nonneg_left (hs.trans hroot) hJ.le).trans ?_
    rw [mul_one_div]
    apply (div_le_iff₀ hQ).mpr
    unfold Q
    have hDR : 4 ≤ (D+4)*(R+1) := by nlinarith only [hD,hR,mul_nonneg hD.le hR.le]
    nlinarith only [hJ,mul_le_mul_of_nonneg_right hDR (show 0 ≤ J+1 by positivity)]
  have hjb : J*c*b ≤ b/256 := by nlinarith only [mul_le_mul_of_nonneg_right hjc hb.le]
  refine ⟨h1,by linarith only [hsmall,hr',hr],by linarith only [hsmall,hsq,hb],?_,?_⟩
  · have h := max_le hjb hsmall
    linarith only [h,hb]
  intro n
  unfold width
  exact (div_le_self (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans (by linarith only [hsq,hb'])
end Glass.TrainMesh12

