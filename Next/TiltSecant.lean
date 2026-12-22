import Next.TiltDeviation

/-! §6.2. At fixed entropy the reciprocal sound speed decreases
with the gap between the two invariants. This also covers two equal pressures. -/

namespace Glass.Tilt

theorem speed_secant {γ : ℝ} (hg : 1 < γ) (i : Bool) (q v Q V S : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧
      orientation i / acousticC γ Q S - orientation i / acousticC γ q S =
        -B * ((zInvariant γ (orientation i) Q V S - zInvariant γ (orientation i) q v S) -
          (zInvariant γ (orientation (!i)) Q V S - zInvariant γ (orientation (!i)) q v S)) := by
  by_cases he : Q = q
  · exact ⟨0,le_rfl,by simp [he]⟩
  have hgap := zGap_strictMono hg S
  have hc : StrictMono (fun a => acousticC γ a S) := by
    apply strictMono_of_deriv_pos
    intro a
    rw [(acousticC_deriv γ a S).deriv]
    exact mul_pos (by linarith [(alpha_bounds hg).2]) (acousticC_pos hg a S)
  let B := (1 / acousticC γ q S - 1 / acousticC γ Q S) /
    (2 * (zGap γ Q S - zGap γ q S))
  have hp : 0 ≤ B := by
    rcases le_total q Q with h|h
    · exact div_nonneg
        (sub_nonneg.mpr (one_div_le_one_div_of_le (acousticC_pos hg q S) (hc.monotone h)))
        (mul_nonneg (by norm_num) (sub_nonneg.mpr (hgap.monotone h)))
    · exact div_nonneg_of_nonpos
        (sub_nonpos.mpr (one_div_le_one_div_of_le (acousticC_pos hg Q S) (hc.monotone h)))
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (hgap.monotone h)))
  have hn : 2 * (zGap γ Q S - zGap γ q S) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr (hgap.injective.ne he))
  have hb : B * (2 * (zGap γ Q S - zGap γ q S)) =
      1 / acousticC γ q S - 1 / acousticC γ Q S := div_mul_cancel₀ _ hn
  refine ⟨B,hp,?_⟩
  simp only [orientation_neg,zInvariant_eq hg]
  linear_combination orientation i * hb

end Glass.Tilt
