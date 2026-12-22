import Next.TiltCompare
import Next.SlabDerivative

open Set
namespace Glass.Tilt
variable {a b t T d r m γ : ℝ} {q v : Plane → ℝ} {S : ℝ → ℝ}

/-- No symmetry of second derivatives or differentiability of a flow
with respect to its initial time is assumed. -/
theorem direct_interval (hg : 1 < γ) (hr : 0 < r) (hd : r < d) (hm : m ≤ 0)
    (hs : Antitone S)
    (he : ∀ x ≤ b, ∀ u ∈ Icc (t-d*(x-a)) (T-r*(x-a)),
      SmoothAt γ q v S (x,u) ∧ 1 / sound γ q S (x,u) < r)
    (hb : ∀ i, ∀ x ≤ b, t-d*(x-a) ≤ T-r*(x-a) →
      deriv (fun y => Z γ q v S i (x,y)) (t-d*(x-a)) ∈ Icc m 0) :
    ∀ i, ∀ x ≤ b, ∀ u ∈ Icc (t-d*(x-a)) (T-r*(x-a)),
      deriv (fun y => Z γ q v S i (x,y)) u ∈ Icc m 0 := by
  intro i x hx u hu
  have h₀ := hu.1.trans hu.2
  rcases h₀.eq_or_lt with h|h
  · rw [← le_antisymm hu.1 (hu.2.trans h.ge)]
    exact hb i x hx h₀
  have hp : (x,u,u) ∈ slab a b t T d r := ⟨hx,hu.1,le_rfl,hu.2⟩
  have hder := ((he x hx u hu).1.1.z_time hg i).hasDerivAt
  constructor
  · have hl := compare_z (σ := -1) hg hr hd hm hs he
      (fun j z hz y hy heq => by
        subst y
        have hle := (hb j z hz hy.2).1
        linarith only [hle])
    have hl' := slope_to_derivative (f := Z γ q v S i) (m := m) (σ := -1)
      hp h hder (hl i)
    simpa using hl'
  · have hu' := compare_z (σ := 1) hg hr hd (le_refl 0) hs he
      (fun j z hz y hy heq => by
        subst y
        simpa using (hb j z hz hy.2).2)
    simpa using slope_to_derivative (f := Z γ q v S i) (m := 0) (σ := 1)
      hp h hder (hu' i)

end Glass.Tilt
