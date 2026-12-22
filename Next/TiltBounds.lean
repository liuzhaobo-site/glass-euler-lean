import Next.TiltInterval
import Next.TiltJacobian
import Paper.Sections.Inverse

/-! §6.2. A one-sided variational equation at each interior point
suffices for the interval bound on both invariant time derivatives. -/

open Set Filter
open scoped Topology
namespace Glass.Tilt

variable {K B : Set Plane} {W : Bool → Plane → ℝ} {γ m : ℝ}
    {P : Plane → ℝ} {S : ℝ → ℝ}

theorem time_interval (hg : 1 < γ) (hk : IsCompact K)
    (hw : ∀ i, ContinuousOn (W i) K)
    (hP : ContinuousOn P K) (hp : ∀ p ∈ K, 0 < P p) (hs : Antitone S)
    (hm : m ≤ 0) (hb : ∀ i, ∀ p ∈ K, p ∈ B → W i p ∈ Icc m 0)
    (he : ∀ i, ∀ p ∈ K, p ∉ B →
      ∃ τ F J : ℝ → ℝ, τ p.1 = p.2 ∧ (∀ᶠ x in 𝓝[<] p.1, (x,τ x) ∈ K) ∧
        HasDerivWithinAt F (beta γ * deriv S p.1 / 2 * (F p.1 - J p.1 * W (!i) p))
          (Iio p.1) p.1 ∧
        HasDerivWithinAt J (-((1-alpha γ)/(2*P p)) * (W i p - W (!i) p) * J p.1)
          (Iio p.1) p.1 ∧
        0 < J p.1 ∧ F p.1 = W i p * J p.1 ∧
        ∀ᶠ x in 𝓝[<] p.1, F x = W i (x,τ x) * J x) :
    ∀ i, ∀ p ∈ K, W i p ∈ Icc m 0 := by
  refine derivative_interval (A := fun p => beta γ * deriv S p.1 / 2)
    (D := fun p => (1-alpha γ)/(2*P p)) hk hw ?_ ?_ ?_ hm hb ?_
  · exact continuousOn_const.div (continuousOn_const.mul hP)
      (fun p h => (mul_pos (by norm_num) (hp p h)).ne')
  · intro p h
    exact div_nonneg (by linarith [(alpha_bounds hg).2])
      (mul_nonneg (by norm_num) (hp p h).le)
  · intro p _
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (beta_pos hg).le hs.deriv_nonpos) (by norm_num)
  intro i p h hn
  obtain ⟨τ,F,J,hτ,hK,hF,hJ,hpos,hx,heq⟩ := he i p h hn
  refine ⟨τ,hτ,hK,?_⟩
  have hj : ∀ᶠ x in 𝓝[<] p.1, 0 < J x :=
    hJ.continuousWithinAt.eventually (Ioi_mem_nhds hpos)
  refine (time_jacobian_within hF hJ hpos hx).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hj,heq] with x h₁ h₂ using ((div_eq_iff h₁.ne').mpr h₂).symm
  · rw [hτ]
    exact ((div_eq_iff hpos.ne').mpr hx).symm

end Glass.Tilt
