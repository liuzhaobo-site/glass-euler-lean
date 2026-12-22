import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The characteristic increment, extended constantly past both time endpoints. -/
noncomputable section
namespace Glass.Tilt

def clipTime (h t : ℝ) := max (-h) (min h t)

def advance (h : ℝ) (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :=
  ∫ s in (0 : ℝ)..clipTime h p.1, F (s,p.2)

variable {h t A C : ℝ} {F G : ℝ × ℝ → ℝ × ℝ}

theorem clipTime_eq (ht : t ∈ Set.Icc (-h) h) : clipTime h t = t := by
  rw [clipTime, min_eq_right ht.2, max_eq_right ht.1]

theorem advance_cont (h : ℝ) (hf : Continuous F) : Continuous (advance h F) := by
  unfold advance
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : ℝ × ℝ) s => F (s,p.2))
  · exact hf.comp (continuous_snd.prodMk continuous_fst.snd)
  · exact continuous_const.max (continuous_const.min continuous_fst)

theorem advance_size (hh : 0 ≤ h) (ha : 0 ≤ A) (hb : ∀ p, ‖F p‖ ≤ A)
    (p : ℝ × ℝ) : ‖advance h F p‖ ≤ A*h := by
  unfold advance
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := A) (f := fun s => F (s,p.2))
    (fun s _ => hb (s,p.2))).trans (mul_le_mul_of_nonneg_left ?_ ha)
  rw [sub_zero, abs_le]
  exact ⟨le_max_left _ _, max_le (neg_nonpos.mpr hh |>.trans hh) (min_le_left _ _)⟩

theorem advance_dist (hh : 0 ≤ h) (hc : 0 ≤ C) (hf : Continuous F) (hg : Continuous G)
    (t x y : ℝ) (hb : ∀ s : ℝ, dist (F (s,x)) (G (s,y)) ≤ C) :
    dist (advance h F (t,x)) (advance h G (t,y)) ≤ C*h := by
  have hfx : Continuous (fun s : ℝ => F (s,x)) := hf.comp (continuous_id.prodMk continuous_const)
  have hgy : Continuous (fun s : ℝ => G (s,y)) := hg.comp (continuous_id.prodMk continuous_const)
  rw [dist_eq_norm_sub]
  change ‖(∫ s in (0 : ℝ)..clipTime h t, F (s,x)) -
    (∫ s in (0 : ℝ)..clipTime h t, G (s,y))‖ ≤ C*h
  rw [← intervalIntegral.integral_sub (hfx.intervalIntegrable _ _) (hgy.intervalIntegrable _ _)]
  exact advance_size (F := fun p => F (p.1,x) - G (p.1,y)) hh hc
    (fun p => by simpa only [dist_eq_norm_sub] using hb p.1) (t,x)

end Glass.Tilt
