import Next.TiltMaximum

/-! The time derivatives obey a coupled equation with a quadratic
term. Only the incoming data have a prescribed sign. -/
open Set
namespace Glass.Tilt

variable {K B : Set Plane} {W : Bool → Plane → ℝ} {m : ℝ} {A D : Plane → ℝ}

theorem derivative_interval (hk : IsCompact K) (hw : ∀ i, ContinuousOn (W i) K)
    (hD : ContinuousOn D K) (hd : ∀ p ∈ K, 0 ≤ D p)
    (ha : ∀ p ∈ K, A p ≤ 0) (hm : m ≤ 0)
    (hb : ∀ i, ∀ p ∈ K, p ∈ B → W i p ∈ Icc m 0)
    (he : ∀ i, ∀ p ∈ K, p ∉ B →
      Along K (W i) p ((A p + D p * W i p) * (W i p - W (!i) p))) :
    ∀ i, ∀ p ∈ K, W i p ∈ Icc m 0 := by
  obtain ⟨L,hL⟩ := hk.exists_bound_of_continuousOn (hD.mul ((hw false).sub (hw true)))
  have hu : ∀ i, ∀ p ∈ K, W i p ≤ 0 := by
    refine two_maximum (L := L) hk hw (B := B) (fun i p hp h => (hb i p hp h).2) ?_
    intro i p hp h hpos hle
    refine ⟨_,he i p hp h,?_⟩
    have h₁ : D p * (W i p - W (!i) p) ≤ L := by
      have hx := hL p hp
      simp only [Real.norm_eq_abs,abs_le,Pi.mul_apply,Pi.sub_apply] at hx
      cases i
      · exact hx.2
      · simp only [Bool.not_true]
        linarith only [hx.1]
    linarith only [mul_le_mul_of_nonneg_right h₁ hpos.le,
      mul_nonpos_of_nonpos_of_nonneg (ha p hp) (sub_nonneg.mpr hle)]
  have hl : ∀ i, ∀ p ∈ K, m - W i p ≤ 0 := by
    refine two_maximum (L := 0) (B := B) (W := fun i p => m - W i p) hk
      (fun i => continuousOn_const.sub (hw i)) (fun i p hp h => sub_nonpos.mpr (hb i p hp h).1) ?_
    intro i p hp h hpos hle
    obtain ⟨τ,hτ,hK,hder⟩ := he i p hp h
    refine ⟨_,⟨τ,hτ,hK,hder.const_sub m⟩,?_⟩
    have hc := add_nonpos (ha p hp)
      (mul_nonpos_of_nonneg_of_nonpos (hd p hp) ((sub_pos.mp hpos).le.trans hm))
    have hl' : W i p ≤ W (!i) p := by linarith only [hle]
    rw [zero_mul]
    exact neg_nonpos.mpr (mul_nonneg_of_nonpos_of_nonpos hc (sub_nonpos.mpr hl'))
  exact fun i p hp => ⟨sub_nonpos.mp (hl i p hp),hu i p hp⟩

end Glass.Tilt
