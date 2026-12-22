import Next.TiltInterval

open Set Filter
open scoped Topology
namespace Glass.Tilt

/-- x is the first coordinate. The shock through (a,t) has slope -d.
The upper truncation has slope -r, strictly between -d and the most
negative characteristic slope. No artificial left boundary is used. -/
def fan (a b t T d r : ℝ) : Set Plane :=
  {p | p.1 ≤ b ∧ t-d*(p.1-a) ≤ p.2 ∧ t+(p.1-a) ≤ p.2 ∧ p.2 ≤ T-r*(p.1-a)}

variable {a b t T d r : ℝ} {p : Plane}

theorem fan_compact (a b t T : ℝ) (hr : 0 < r) (hd : r < d) :
    IsCompact (fan a b t T d r) := by
  let l := (T-t)/(d-r)
  apply (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (a-l) b ×ˢ Icc (t-l) (T+r*l))).of_isClosed_subset
  · have h₁ : IsClosed {p : Plane | p.1 ≤ b} := isClosed_le continuous_fst continuous_const
    have h₂ : IsClosed {p : Plane | t-d*(p.1-a) ≤ p.2} :=
      isClosed_le (show Continuous (fun p : Plane => t-d*(p.1-a)) by fun_prop) continuous_snd
    have h₃ : IsClosed {p : Plane | t+(p.1-a) ≤ p.2} :=
      isClosed_le (show Continuous (fun p : Plane => t+(p.1-a)) by fun_prop) continuous_snd
    have h₄ : IsClosed {p : Plane | p.2 ≤ T-r*(p.1-a)} :=
      isClosed_le continuous_snd (show Continuous (fun p : Plane => T-r*(p.1-a)) by fun_prop)
    exact h₁.inter (h₂.inter (h₃.inter h₄))
  · rintro p ⟨hp,h₁,h₂,h₃⟩
    have hl : a-p.1 ≤ l := (le_div_iff₀ (sub_pos.mpr hd)).mpr (by linarith only [h₁,h₃])
    exact ⟨⟨by linarith only [hl],hp⟩,by linarith only [h₂,hl],
      by linarith only [h₃,mul_le_mul_of_nonneg_left hl hr.le]⟩

theorem fan_back (hp : p ∈ fan a b t T d r) (ha : t-d*(p.1-a) < p.2)
    (hr : r ≤ 1) {τ : ℝ → ℝ} {s : ℝ} (ht : τ p.1 = p.2)
    (hd : HasDerivWithinAt τ s (Iio p.1) p.1) (hs : |s| < r) :
    ∀ᶠ y in 𝓝[<] p.1, (y,τ y) ∈ fan a b t T d r := by
  have h := (hasDerivWithinAt_iff_tendsto_slope'
    (show p.1 ∉ Iio p.1 from lt_irrefl p.1)).mp hd
  have hc : Continuous (fun x : ℝ => t-d*(x-a)) := by fun_prop
  have he : ∀ᶠ y in 𝓝[<] p.1, t-d*(y-a) < τ y :=
    (hc.continuousWithinAt.tendsto.eventually_lt hd.continuousWithinAt.tendsto
      (show t-d*(p.1-a) < τ p.1 by rwa [ht]))
  filter_upwards [h.abs.eventually (gt_mem_nhds hs),he,self_mem_nhdsWithin] with y h₁ h₂ h₃
  change |slope τ p.1 y| < r at h₁
  change y < p.1 at h₃
  rw [slope_def_field, ht, abs_div, abs_of_neg (sub_neg.mpr h₃),
    div_lt_iff₀ (neg_pos.mpr (sub_neg.mpr h₃)),abs_lt] at h₁
  exact ⟨h₃.le.trans hp.1,h₂.le,
    show t+(y-a) ≤ τ y by
      linarith only [h₁.1,hp.2.2.1,mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr h₃.le)],
    show τ y ≤ T-r*(y-a) by linarith only [h₁.2,hp.2.2.2]⟩

theorem fan_zero {W : Bool → Plane → ℝ} {A : Plane → ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hd : r < d)
    (hw : ∀ i, ContinuousOn (W i) (fan a b t T d r))
    (ha : ∀ p ∈ fan a b t T d r, A p ≤ 0)
    (hb : ∀ i, ∀ p ∈ fan a b t T d r, p.1 ≤ a → t-d*(p.1-a) = p.2 → W i p = 0)
    (he : ∀ i, ∀ p ∈ fan a b t T d r, t-d*(p.1-a) < p.2 →
      ∃ (τ : ℝ → ℝ) (s : ℝ), τ p.1 = p.2 ∧
        HasDerivWithinAt τ s (Iio p.1) p.1 ∧ |s| < r ∧
        HasDerivWithinAt (fun x => W i (x,τ x))
          (A p * (W i p - W (!i) p)) (Iio p.1) p.1) :
    ∀ i, ∀ p ∈ fan a b t T d r, W i p = 0 := by
  have h := derivative_interval (fan_compact a b t T hr hd) hw
    (B := {p | t-d*(p.1-a) = p.2}) (D := fun _ => 0) continuousOn_const
    (fun _ _ => le_rfl) ha (le_refl 0)
    (by
      intro i p hp h
      change t-d*(p.1-a) = p.2 at h
      have hx : p.1 ≤ a := by
        by_contra! hl
        linarith only [mul_pos (hr.trans hd) (sub_pos.mpr hl),h,hp.2.2.1,hl]
      simp [hb i p hp hx h])
    (by
      intro i p hp h
      have hx : t-d*(p.1-a) < p.2 := lt_of_le_of_ne hp.2.1 h
      obtain ⟨τ,s,hτ,hs,hs',hW⟩ := he i p hp hx
      exact ⟨τ,hτ,fan_back hp hx hr' hτ hs hs',by simpa using hW⟩)
  exact fun i p hp => (h i p hp).2.antisymm (h i p hp).1

end Glass.Tilt
