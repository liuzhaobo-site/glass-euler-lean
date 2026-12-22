import Next.TiltFan
import Next.TiltRiemann

/-! Terminal constancy of (q,v) follows directly from the physical
differential equations. No global parametrization of characteristic
curves is needed for this conclusion. -/
noncomputable section
open Set Real
namespace Glass.Tilt
variable {γ a b t T r d q₀ v₀ : ℝ} {q v : Plane → ℝ} {S : ℝ → ℝ}

def orientation (i : Bool) : ℝ := if i then 1 else -1

theorem orientation_neg (i : Bool) : orientation (!i) = -orientation i := by
  cases i <;> simp [orientation]

def deviation (γ q₀ v₀ : ℝ) (q v : Plane → ℝ) (S : ℝ → ℝ) (i : Bool) (p : Plane) :=
  zInvariant γ (orientation i) (q (p.2,p.1)) (v (p.2,p.1)) (S p.1) -
  zInvariant γ (orientation i) q₀ v₀ (S p.1)

theorem deviation_zero (hg : 1 < γ) {p : Plane}
    (h : ∀ i, deviation γ q₀ v₀ q v S i p = 0) :
    q (p.2,p.1) = q₀ ∧ v (p.2,p.1) = v₀ := by
  have h₁ := h true
  have h₂ := h false
  simp only [deviation,zInvariant_eq hg,orientation,ite_true,Bool.false_eq_true,ite_false] at h₁ h₂
  exact ⟨(zGap_strictMono hg (S p.1)).injective (by linarith),by linarith⟩

def AcousticAt (γ : ℝ) (q v : Plane → ℝ) (S : ℝ → ℝ) (p : Plane) : Prop :=
  DifferentiableAt ℝ q (p.2,p.1) ∧ DifferentiableAt ℝ v (p.2,p.1) ∧
  DifferentiableAt ℝ S p.1 ∧
  deriv (fun y => exp (q (p.2,y))) p.1 = -deriv (fun u => v (u,p.1)) p.2 ∧
  deriv (fun y => v (p.2,y)) p.1 =
    -deriv (fun u => exp (q (u,p.1))) p.2 / (acousticC γ (q (p.2,p.1)) (S p.1))^2

theorem deviation_along (hg : 1 < γ) {p : Plane} (he : AcousticAt γ q v S p)
    (i : Bool) (q₀ v₀ : ℝ)
    {τ : ℝ → ℝ} (ht : τ p.1 = p.2)
    (hd : HasDerivAt τ (orientation i / acousticC γ (q (p.2,p.1)) (S p.1)) p.1) :
    HasDerivAt (fun y => deviation γ q₀ v₀ q v S i (y,τ y))
      (beta γ * deriv S p.1 / 2 * (deviation γ q₀ v₀ q v S i p -
        deviation γ q₀ v₀ q v S (!i) p)) p.1 := by
  obtain ⟨hq,hv,hs,hP,hV⟩ := he
  have hi : orientation i = -1 ∨ orientation i = 1 := by cases i <;> simp [orientation]
  have h₁ := tilt_riemann_physical hg hi (x := p.1) (Γ := τ) (S := S) (c := acousticC γ (q (p.2,p.1)) (S p.1)) (q := q) (v := v)
    (by rw [ht]) hd (by rwa [ht]) (by rwa [ht]) hs.hasDerivAt
    (by rwa [ht]) (by rwa [ht])
  have h₂ := tilt_riemann hg (ε := orientation i)
    (hasDerivAt_const p.1 q₀) (hasDerivAt_const p.1 v₀) hs.hasDerivAt (by simp)
  rw [ht] at h₁
  unfold deviation
  rw [orientation_neg]
  convert h₁.sub h₂ using 1
  ring

end Glass.Tilt
