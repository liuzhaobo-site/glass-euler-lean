import Next.TiltStability
import Paper.Sections.Inverse

open Real Set
namespace Glass.Tilt

variable {γ q Q S m δ b d : ℝ}

theorem gap_pressure (hg : 1 < γ) (hm : 0 < m) (hδ : 0 ≤ δ)
    (h : m ≤ zGap γ q S) (he : zGap γ Q S - zGap γ q S ≤ 2*δ) :
    Q-q ≤ 2*δ / (alpha γ*m) := by
  have ha := (alpha_bounds hg).1
  by_cases hp : Q ≤ q
  · exact (sub_nonpos.mpr hp).trans (by positivity)
  have hr := mul_le_mul_of_nonneg_right (add_one_le_exp (alpha γ*(Q-q))) (zGap_pos hg q S).le
  have hid : exp (alpha γ*(Q-q))*zGap γ q S = zGap γ Q S := by
    unfold zGap gasH
    rw [← mul_div_assoc,← exp_add]
    congr 2
    ring
  rw [hid] at hr
  apply (le_div_iff₀ (by positivity : 0 < alpha γ*m)).mpr
  linarith only [hr,he,mul_le_mul_of_nonneg_left h (mul_pos ha (sub_pos.mpr (lt_of_not_ge hp))).le]

theorem sound_ratio (hg : 1 < γ) (hb : 0 < b)
    (hp : Q-q ≤ b/32) :
    (1-b/32)*acousticC γ Q S ≤ acousticC γ q S := by
  have ha := alpha_bounds hg
  have h : -(b/32) ≤ (1-alpha γ)*(q-Q) := by
    linarith only [mul_le_mul_of_nonneg_left hp
      (show 0 ≤ 1-alpha γ by linarith),mul_pos ha.1 hb]
  have he : exp ((1-alpha γ)*(q-Q))*acousticC γ Q S = acousticC γ q S := by
    unfold acousticC cOut
    rw [mul_left_comm,← exp_add]
    congr 2
    ring
  exact (mul_le_mul_of_nonneg_right
    (show 1-b/32 ≤ exp ((1-alpha γ)*(q-Q)) by
      linarith only [h,add_one_le_exp ((1-alpha γ)*(q-Q))])
    (acousticC_pos hg Q S).le).trans_eq he

/-- The lower bound on the transmitted pressure jump feeds an
improved inverse-speed bound at all states in the comparison rectangle. -/
theorem improved_gap (hg : 1 < γ) (hb : 0 < b) (hb' : b ≤ 1/4)
    (hd : 0 < d) (htr : b/2 ≤ d) (hu : d ≤ 2*b)
    (hvel : acousticC γ Q S * chi γ (-d) = chi γ b)
    (hp : Q-q ≤ b/32) :
    1/acousticC γ q S < (1-b/32)/chi γ b := by
  have hq := acousticC_pos hg q S
  have hQ := acousticC_pos hg Q S
  have hχ := chi_pos hg b
  have hs := transmitted_gap hg hd
    (by linarith only [hb',hu])
  have hlt : chi γ (-d) < (1-b/32)*(1-b/32) := by
    nlinarith only [hs,htr,sq_pos_of_pos hb]
  rw [div_lt_div_iff₀ hq hχ,one_mul,← hvel]
  calc
    _ < acousticC γ Q S * ((1-b/32)*(1-b/32)) :=
      mul_lt_mul_of_pos_left hlt hQ
    _ = (1-b/32)*((1-b/32)*acousticC γ Q S) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sound_ratio hg hb hp) (by linarith only [hb'])

end Glass.Tilt
