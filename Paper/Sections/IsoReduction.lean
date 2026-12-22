import Paper.Sections.Transfer

/-! A finite number of full crossings, followed by one crossing of the
remaining strength. Each crossing ends with an equal-entropy reset. -/
namespace Glass

theorem constant_of_iso (iso : IsoControl) : ConstantControl := by
  intro γ hg K hK hk
  obtain ⟨c,r,A,hc,hr,hA,step⟩ := shock_step iso hg hK hk
  obtain ⟨B,hB,split⟩ := shock_crossings hg
  let d := min c 1
  have hd : 0 < d := lt_min hc one_pos
  refine ⟨d,min r (1/2),A*B*(1+(d^3)⁻¹),hd,by positivity,by positivity,?_⟩
  intro p hp L ρ hL hρ hρr u v hu hv hup hvp hgap
  have hdρ := mul_pos hd hρ
  have hsmall : d*ρ ≤ 1/2 :=
    (mul_le_of_le_one_left hρ.le (min_le_right c 1)).trans (le_min_iff.mp hρr).2
  have hbudget : d*ρ ≤ c*ρ := mul_le_mul_of_nonneg_right (min_le_left c 1) hρ.le
  let H := entropy γ v - entropy γ u
  obtain ⟨n,b,hb,hb',he,hcount,_⟩ := split (d*ρ) H hdρ hsmall hgap
  have hfull := jump_pos hg hdρ
  have hlast : 0 ≤ jump γ b := by
    rw [← jump_zero γ]
    exact (jump_strictMono hg).monotone hb
  have chain (i : ℕ) :
      ∀ w : State, Physical γ w → ‖w-p‖ ≤ d*ρ →
      entropy γ v - entropy γ w = (i : ℝ)*jump γ (d*ρ) + jump γ b →
      Reach γ L (((i : ℝ)+1)*(A*L)) p ρ (const w) v := by
    induction i with
    | zero =>
      intro w hw hwp hwv
      simp only [Nat.cast_zero, zero_mul, zero_add, one_mul] at hwv ⊢
      exact step p hp L ρ b hL hρ (le_min_iff.mp hρr).1 hb (hb'.trans hbudget)
        w v hw hv (hwp.trans hbudget) (hvp.trans hbudget) (by linarith only [hwv])
    | succ i ih =>
      intro w hw hwp hwv
      rw [Nat.cast_succ] at hwv ⊢
      have hmid : entropy γ w + jump γ (d*ρ) ∈ Set.Icc (entropy γ w) (entropy γ v) := by
        refine ⟨le_add_of_nonneg_right hfull.le,?_⟩
        linarith only [hwv,hlast,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hfull.le]
      obtain ⟨z,hz,hzp,hzS⟩ := entropy_between hg hw hv hwp hvp hmid
      have first := step p hp L ρ (d*ρ) hL hρ (le_min_iff.mp hρr).1 hdρ.le hbudget
        w z hw hz (hwp.trans hbudget) (hzp.trans hbudget) hzS
      have rest := ih z hz hzp (by linarith only [hwv,hzS])
      rw [show ((i : ℝ)+1+1)*(A*L) = A*L+((i : ℝ)+1)*(A*L) by ring]
      exact reach_trans hg first rest
  apply reach_wait hg hL (chain n u hu hup he)
  have hscale : 1 + H/(d*ρ)^3 ≤ (1+(d^3)⁻¹)*(1+H/ρ^3) := by
    have hH : 0 ≤ H := hgap
    rw [mul_pow, div_mul_eq_div_div_swap, div_eq_mul_inv (H/ρ^3)]
    linarith only [show 0 ≤ H/ρ^3 by positivity, show 0 ≤ (d^3)⁻¹ by positivity]
  refine (mul_le_mul_of_nonneg_right
    (hcount.trans (mul_le_mul_of_nonneg_left hscale hB.le)) (mul_pos hA hL).le).trans_eq ?_
  unfold H
  ring

end Glass
