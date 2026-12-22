import Next.TiltSpeeds

/-! §6.2. A strict upper bound on all three tilted characteristic
speeds after scaling by the difference of the two truncation slopes. -/
namespace Glass

theorem exit_speed {γ b c : ℝ} (hg : 1 < γ) (hb : 0 < b) (hc : 0 < c)
    (hs : 1/c < (1-b/32)/chi γ b) :
    let d := 1/chi γ b
    let r := (1-b/64)/chi γ b
    0 < d-r ∧ (d-r)*((-c)/(1+(-c)/chi γ b)) < 1/2 ∧
      ∀ s : ℝ, s = -c ∨ s = 0 ∨ s = c →
        0 ≤ s/(1+s/chi γ b) ∧ (d-r)*(s/(1+s/chi γ b)) < 1/2 := by
  intro d r
  have hχ := chi_pos hg b
  have hgap := (div_lt_div_iff₀ hc hχ).mp hs
  have hfast : chi γ b < c := by linarith only [hgap,mul_pos hb hc]
  obtain ⟨hzero,hpos,hord⟩ := tilt_speed_order hχ hfast
  have hn := (tilt_speed_denominators hχ hfast).1
  have he : d-r = (b/64)/chi γ b := by
    unfold d r
    rw [← sub_div]
    ring
  have hd : 0 < d-r := he.symm ▸ div_pos (by positivity) hχ
  have hu : (d-r)*((-c)/(1+(-c)/chi γ b)) < 1/2 := by
    rw [he,div_mul_div_comm,div_lt_iff_of_neg (mul_neg_of_pos_of_neg hχ hn),
      mul_add,mul_one,mul_div_cancel₀ _ hχ.ne']
    linarith only [hgap]
  refine ⟨hd,hu,?_⟩
  intro s h
  rcases h with rfl | rfl | rfl
  · exact ⟨(hpos.trans hord).le,hu⟩
  · rw [hzero]
    norm_num
  · exact ⟨hpos.le,(mul_lt_mul_of_pos_left hord hd).trans hu⟩

end Glass
