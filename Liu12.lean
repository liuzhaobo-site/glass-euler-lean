import Jump12
import RH12

open Real Set
namespace Glass.New12

variable {γ s : ℝ} {u v : State}

theorem rh_reverse (h : s • (v-u) = flux γ v - flux γ u) :
    s • (u-v) = flux γ u - flux γ v := by
  rw [← neg_sub v u,smul_neg,h,neg_sub]

theorem liu_entropy (hg : 1 < γ) (hu : Physical γ u) (hv : Physical γ v)
    (hne : u ≠ v) (hs : s ≠ 0) (h : s • (v-u) = flux γ v - flux γ u) :
    let b := log (pressure γ v) - log (pressure γ u)
    (Liu γ u s b ↔ ∀ E Q, EntropyPair γ E Q → Q v-Q u ≤ s*(E v-E u)) ∧
    (Liu γ u s b ↔ s*b < 0) := by
  intro b
  obtain ⟨hb,hd,he⟩ := rh_jump hg hu hv hne hs h
  change b ≠ 0 at hb
  rw [jump_all_pairs hg hu hv h, he, liu_iff hg hu hs hd]
  refine ⟨Iff.rfl,?_⟩
  rcases hb.lt_or_gt with hn|hp
  · have hj : jump γ b < 0 := by simpa using jump_strictMono hg hn
    rcases hs.lt_or_gt with hs|hs
    · exact iff_of_false (not_le.mpr (mul_neg_of_pos_of_neg (neg_pos.mpr hs) hj))
        (not_lt.mpr (mul_pos_of_neg_of_neg hs hn).le)
    · exact iff_of_true (mul_pos_of_neg_of_neg (neg_neg_of_pos hs) hj).le
        (mul_neg_of_pos_of_neg hs hn)
  · have hj := jump_pos hg hp
    rcases hs.lt_or_gt with hs|hs
    · exact iff_of_true (mul_pos (neg_pos.mpr hs) hj).le (mul_neg_of_neg_of_pos hs hp)
    · exact iff_of_false (not_le.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hs) hj))
        (not_lt.mpr (mul_pos hs hp).le)

theorem lax_sandwich (hg : 1 < γ) (hu : Physical γ u) (hv : Physical γ v)
    (hne : u ≠ v) (hs : s ≠ 0) (h : s • (v-u) = flux γ v - flux γ u)
    (had : 0 ≤ -s*(entropy γ v-entropy γ u)) :
    (s < 0 ∧ -shockSpeed γ v 0 < s ∧ s < -shockSpeed γ u 0) ∨
    (0 < s ∧ shockSpeed γ v 0 < s ∧ s < shockSpeed γ u 0) := by
  have H := liu_entropy hg hu hv hne hs h
  have hsg := H.2.mp (H.1.mpr ((jump_all_pairs hg hu hv h).mpr had))
  have h₁ := (rh_jump hg hu hv hne hs h).2.1
  have h₂ := (rh_jump hg hv hu hne.symm hs (rh_reverse h)).2.1
  rcases mul_neg_iff.mp hsg with ⟨hp,hn⟩|⟨hn,hp⟩
  · rw [abs_of_pos hp] at h₁ h₂
    exact Or.inr ⟨hp,(shockSpeed_strictMono hg hv (sub_pos.mpr (sub_neg.mp hn))).trans_eq h₂.symm,
      h₁.trans_lt (shockSpeed_strictMono hg hu hn)⟩
  · rw [abs_of_neg hn] at h₁ h₂
    refine Or.inl ⟨hn,?_,?_⟩
    · linarith only [h₂,shockSpeed_strictMono hg hv (sub_neg.mpr (sub_pos.mp hp))]
    · linarith only [h₁,shockSpeed_strictMono hg hu hp]

theorem production_density (hg : 1 < γ) (hu : Physical γ u) (hv : Physical γ v)
    (hne : u ≠ v) (hs : s ≠ 0) (h : s • (v-u) = flux γ v - flux γ u)
    (had : 0 ≤ -s*(entropy γ v-entropy γ u)) :
    let b := |log (pressure γ v)-log (pressure γ u)|
    let D := -s*(entropy γ v-entropy γ u)/b
    0 < b ∧ D = |s| * jump γ b/b ∧
      (b ≤ 1/2 → D ≤ |s| * (2*shockCoeff γ/3)*b^2) := by
  intro b D
  obtain ⟨hb,_,he⟩ := rh_jump hg hu hv hne hs h
  have hp : 0 < b := abs_pos.mpr hb
  have ha : |entropy γ v-entropy γ u| = jump γ b := by
    rw [he]
    unfold b
    rcases hb.lt_or_gt with hn|hp
    · rw [abs_of_neg hn,jump_neg hg,abs_of_neg (by simpa using jump_strictMono hg hn)]
    · rw [abs_of_pos hp,abs_of_pos (jump_pos hg hp)]
  have eq : D = |s| * jump γ b/b := by
    unfold D
    rw [← abs_of_nonneg had,abs_mul,abs_neg,ha]
  refine ⟨hp,eq,fun hsmall => ?_⟩
  rw [eq,div_le_iff₀ hp]
  exact (mul_le_mul_of_nonneg_left (jump_bounds hg hp hsmall).2 (abs_nonneg s)).trans_eq (by ring)

end Glass.New12

