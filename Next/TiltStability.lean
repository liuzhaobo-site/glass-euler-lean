import Next.TiltStrip

open Real Set
namespace Glass.Tilt

variable {a b t T d r γ q₀ v₀ δ : ℝ} {q v : Plane → ℝ} {S : ℝ → ℝ}

/-- A rectangle for the two deviations from any constant acoustic
state at the same spatial entropy. No time derivative signs are needed. -/
theorem deviation_bound (hg : 1 < γ) (hr : 0 < r) (hd : r < d)
    (hs : Antitone S)
    (he : ∀ p ∈ strip a b t T d r, AcousticAt γ q v S p ∧ 1 / sound γ q S p < r)
    (hb : ∀ i, ∀ p ∈ strip a b t T d r, t-d*(p.1-a) = p.2 →
      |deviation γ q₀ v₀ q v S i p| ≤ δ) :
    ∀ i, ∀ p ∈ strip a b t T d r, |deviation γ q₀ v₀ q v S i p| ≤ δ := by
  let W := deviation γ q₀ v₀ q v S
  have hcont (i) : ContinuousOn (W i) (strip a b t T d r) := by
    intro p hp
    have h := (he p hp).1
    have h₁ := h.z_cont hg i
    have h₂ : ContinuousAt (Z γ (fun _ => q₀) (fun _ => v₀) S i) p := by
      have hconst : AcousticAt γ (fun _ => q₀) (fun _ => v₀) S p := by
        refine ⟨differentiableAt_const _,differentiableAt_const _,h.2.2.1,?_,?_⟩ <;> simp
      exact hconst.z_cont hg i
    exact (h₁.sub h₂).continuousWithinAt
  have aux (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      ∀ i, ∀ p ∈ strip a b t T d r, σ * W i p - δ ≤ 0 := by
    refine two_maximum (W := fun i p => σ * W i p - δ)
      (L := 0) (B := {p | t-d*(p.1-a) = p.2}) (strip_compact a b t T hr hd)
      (fun i => (continuousOn_const.mul (hcont i)).sub continuousOn_const) ?_ ?_
    · intro i p hp h
      have hu : |W i p| ≤ δ := hb i p hp h
      rcases hσ with rfl|rfl <;> linarith only [abs_le.mp hu]
    intro i p hp h _ hle
    let s := speed γ q S i p
    have hs' : |s| < r := by
      have hpos : 0 < sound γ q S p := acousticC_pos hg _ _
      have hi : |orientation i| = 1 := by cases i <;> simp [orientation]
      unfold s speed
      rw [abs_div,hi,abs_of_pos hpos]
      exact (he p hp).2
    have hτ := tangent_deriv p.1 p.2 s
    have hh := deviation_along hg (he p hp).1 i q₀ v₀ (tangent_at p.1 p.2 s) hτ
    refine ⟨_,⟨_,tangent_at _ _ s,strip_back hp (lt_of_le_of_ne hp.2.1 h) hs',
      ((hh.const_mul σ).sub_const δ).hasDerivWithinAt⟩,?_⟩
    have hA : beta γ * deriv S p.1 / 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (beta_pos hg).le hs.deriv_nonpos) (by norm_num)
    have hh' : 0 ≤ σ * (W i p - W (!i) p) := by linarith only [hle]
    change σ * (_ * (W i p - W (!i) p)) ≤ _
    linarith only [mul_nonpos_of_nonpos_of_nonneg hA hh']
  intro i p hp
  change |W i p| ≤ δ
  rw [abs_le]
  constructor <;> linarith only [aux 1 (.inl rfl) i p hp,aux (-1) (.inr rfl) i p hp]

end Glass.Tilt
