import Next.TiltPropagate

open Set Real
namespace Glass.Tilt

variable {γ r d q₀ v₀ : ℝ} {q v : Plane → ℝ} {S : ℝ → ℝ}

/-- At T*=4 take d=1/χ(b). The upper time cutoff is chosen to
contain the complete terminal slice. -/
theorem terminal (hg : 1 < γ) (hr : 0 < r) (hrd : r < d) (hd : d ≤ 1)
    (hs : Antitone S)
    (he : ∀ x ≤ (1:ℝ), ∀ t ≥ 4+d*(1-x), AcousticAt γ q v S (x,t))
    (hc : ∀ x ≤ (1:ℝ), ∀ t ≥ 4+d*(1-x), 1 / acousticC γ (q (t,x)) (S x) < r)
    (hb : ∀ x ≤ (-1/4:ℝ), q (4+d*(1-x),x) = q₀ ∧ v (4+d*(1-x),x) = v₀) :
    ∀ x ∈ Icc (0:ℝ) 1, ∀ t ≥ 4+d*(1+1/4)+x+1/4, q (t,x) = q₀ ∧ v (t,x) = v₀ := by
  intro x hx u hu
  let t := 4+d*(1+1/4)
  let T := u+r*(x+1/4)
  let K := fan (-1/4) 1 t T d r
  have heq (y : ℝ) : t-d*(y-(-1/4)) = 4+d*(1-y) := by unfold t; ring
  have hK (p : Plane) (hp : p ∈ K) : 4+d*(1-p.1) ≤ p.2 := by
    rw [← heq]; exact hp.2.1
  have hx' : (x,u) ∈ K := by
    refine ⟨hx.2,?_,?_,?_⟩ <;> dsimp [t,T]
    · linarith only [hu,hx.1,mul_nonneg (hr.trans hrd).le hx.1,hr.trans hrd]
    · linarith only [hu]
    · linarith
  exact propagate hg hr (hrd.le.trans hd) hrd hs
    (fun p hp => he p.1 hp.1 p.2 (hK p hp))
    (fun p hp => hc p.1 hp.1 p.2 (hK p hp))
    (fun y hy => by rw [heq]; exact hb y hy) (x,u) hx'

theorem at_eight (hg : 1 < γ) (hr : 0 < r) (hrd : r < d) (hd : d ≤ 1)
    (hs : Antitone S)
    (he : ∀ x ≤ (1:ℝ), ∀ t ≥ 4+d*(1-x), AcousticAt γ q v S (x,t))
    (hc : ∀ x ≤ (1:ℝ), ∀ t ≥ 4+d*(1-x), 1 / acousticC γ (q (t,x)) (S x) < r)
    (hb : ∀ x ≤ (-1/4:ℝ), q (4+d*(1-x),x) = q₀ ∧ v (4+d*(1-x),x) = v₀) :
    ∀ x ∈ Icc (0:ℝ) 1, q (8,x) = q₀ ∧ v (8,x) = v₀ :=
  fun x hx => terminal hg hr hrd hd hs he hc hb x hx 8 (by linarith only [hx.2,hd])

end Glass.Tilt
