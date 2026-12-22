import Next.RiemannCurve
import Paper.Sections.PrincipalFlux

open Real
namespace Glass

/-- The incident state is on the left for the negative family and on the
right for the positive family. In either case s is outgoing minus incident
log pressure, so the signed left-to-right spatial strength is -s. -/
noncomputable def waveState (γ ε q v S s : ℝ) :=
  gasState γ (q+s) (v+ε*(exp q/acousticC γ q S)*wavePsi γ s) (S+jump γ (max s 0))

variable {γ ε : ℝ}

theorem waveState_zero (hg : 1 < γ) (ε q v S : ℝ) :
    waveState γ ε q v S 0 = gasState γ q v S := by
  simp [waveState,wavePsi_zero hg]

theorem waveState_rh (hg : 1 < γ) (he : ε = -1 ∨ ε = 1) (q v S : ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    flux γ (waveState γ ε q v S s) - flux γ (gasState γ q v S) =
      (ε * acousticC γ q S * chi γ s) • (waveState γ ε q v S s - gasState γ q v S) := by
  have h : ε * (exp q / acousticC γ q S) * wavePsi γ s =
      (exp (q+s) - exp q) / (ε * acousticC γ q S * chi γ s) := by
    rw [wavePsi,ite_eq_left hs,exp_add]
    rcases he with rfl|rfl <;> simp [div_eq_mul_inv,mul_inv_rev] <;> ring
  rw [waveState,h,max_eq_left hs]
  exact signed_gas_rh hg he q v S s

/-- The parameter of the integral curve from incident to outgoing is εs.
The positive family traverses this curve in reverse spatial order. -/
theorem waveState_simple (hg : 1 < γ) (he : ε = -1 ∨ ε = 1) (q v S : ℝ)
    {s : ℝ} (hs : s ≤ 0) :
    waveState γ ε q v S s =
      gasState γ (simpleQ ε q (ε*s)) (simpleV γ ε q v S (ε*s)) S := by
  have hq : simpleQ ε q (ε*s) = q+s := by
    rcases he with rfl|rfl <;> simp [simpleQ]
  have hψ : wavePsi γ s = (exp (alpha γ*s) - 1) / alpha γ := by
    rcases hs.eq_or_lt with h|h
    · subst s
      simp [wavePsi_zero hg]
    · exact ite_eq_right h.not_ge
  have hH : gasH γ (q+s) S = gasH γ q S * exp (alpha γ*s) := by
    rw [gasH,gasH,← exp_add]
    congr 1
    ring
  rw [waveState,max_eq_right hs,jump_zero,add_zero,simpleV,hq,hH,hψ,pressure_div_c hg]
  congr 1
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Glass
