import Next.TrainProfile
import Next.JoinWindow

open Set MeasureTheory
open scoped ContDiff ENNReal
namespace Glass

theorem train_left_near {γ : ℝ} (hg : 1 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {b c : ℝ} (h : TrainData n c b), 0 ≤ b → b ≤ 1 → c ≤ 1 →
      Near 1 (reference γ) (C*b) (fun x => trainState γ (trainQ b h.w h.z (x-1))) := by
  have hd : ContDiff ℝ 1 (trainState γ) :=
    ((rowGas_smooth γ).comp
      (show ContDiff ℝ ∞ (fun q : ℝ => (q,q,entropy γ (reference γ))) by fun_prop)).of_le
      (by decide)
  obtain ⟨D,hD⟩ := hd.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := (0:ℝ)) (b := 2))
  refine ⟨3*(D:ℝ)+1,by positivity,?_⟩
  intro n b c h hb hb' hc
  obtain ⟨_,hr,hv⟩ := train_profile h hb hc
  have hx (x) : trainQ b h.w h.z (x-1) ∈ Icc (0:ℝ) 2 :=
    ⟨hb.trans (hr _).1,(hr _).2.trans (by linarith only [hb'])⟩
  have hbD : 0 ≤ (D:ℝ)*b := by positivity
  refine near_limit (a := D*(2*b)) ⟨by positivity,by linarith only [hbD,hb]⟩ ?_ ?_
  · intro x
    have hh := hD.norm_sub_le (hx x) (show (0:ℝ) ∈ Icc 0 2 by norm_num)
    rw [train_zero hg,sub_zero,Real.norm_eq_abs,abs_of_nonneg (hx x).1] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hr _).2 D.coe_nonneg)
  have hh := hD.comp_eVariationOn_le (show MapsTo
    (fun x => trainQ b h.w h.z (x-1)) (Ioo 0 1) (Icc 0 2) from fun x _ => hx x)
  refine hh.trans ((mul_le_mul_right hv _).trans ?_)
  rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul D.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hb])

theorem train_near {γ : ℝ} (hg : 1 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {b c : ℝ} {f : Profile} (h : TrainData n c b),
      0 ≤ b → b ≤ 1 → c ≤ 1 → Near 1 (reference γ) b f →
      Near 2 (reference γ) (C*b) (fun x => train γ b h.w h.z f (x-1)) := by
  obtain ⟨C,hC,H⟩ := train_left_near hg
  refine ⟨5*(C+1),by positivity,?_⟩
  intro n b c f h hb hb' hc hf
  rw [show 5*(C+1)*b = 5*(C*b+b) by ring]
  refine near_slice_eq (join_window (mul_nonneg hC.le hb) hb (H h hb hb' hc) hf) ?_
  unfold SliceEq dx
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae (volume.ae_ne (1:ℝ))]
    with x hx hne
  rcases lt_or_gt_of_ne hne with h₁|h₁
  · have hl : x-1 ∈ Ioo (-1:ℝ) 0 := ⟨by linarith [hx.1],by linarith⟩
    have hr : x-1 ∉ Ioo (0:ℝ) 1 := fun h => hl.2.not_ge h.1.le
    simp [train,h₁,hr,hl]
  · have hr : x-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith [hx.2]⟩
    simp [train,hr,not_lt.mpr h₁.le]

end Glass
