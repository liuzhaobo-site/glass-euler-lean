import Paper.Sections.RelativeFlux
import Paper.Sections.Characteristics

open Filter Real
open scoped Topology
noncomputable section
namespace Glass
variable {γ : ℝ} {u : State}

private abbrev evF (i : Fin 3) : State →L[ℝ] ℝ := EuclideanSpace.proj i

theorem flux_rows (hu : Physical γ u) (w : State) :
    let A := fderiv ℝ (flux γ) u
    A w 0 = -w 1 ∧ A w 1 = fderiv ℝ (pressure γ) u w ∧
      A w 2 = pressure γ u * w 1 + u 1 * (A w 1) := by
  have hD := (flux_diff hu).hasFDerivAt
  have hp := (pressure_diff hu).hasFDerivAt
  have hv : HasFDerivAt (fun v : State => v 1) (evF 1) u := (evF 1).hasFDerivAt
  have h₀ := ((evF 0).hasFDerivAt.comp u hD).unique hv.neg
  have h₁ := ((evF 1).hasFDerivAt.comp u hD).unique hp
  have h₂ := ((evF 2).hasFDerivAt.comp u hD).unique (hp.mul hv)
  intro A
  have e : A w 1 = fderiv ℝ (pressure γ) u w := DFunLike.congr_fun h₁ w
  refine ⟨DFunLike.congr_fun h₀ w,e,?_⟩
  rw [e]
  exact DFunLike.congr_fun h₂ w

theorem pressure_row (hu : Physical γ u) (w : State) :
    u 0 * fderiv ℝ (pressure γ) u w + pressure γ u * w 0 =
      (γ-1) * (w 2 - u 1*w 1) := by
  have hc (i : Fin 3) : HasFDerivAt (fun v : State => v i) (evF i) u :=
    (evF i).hasFDerivAt
  have hne : ∀ᶠ v : State in 𝓝 u, 0 < v 0 :=
    (evF 0).continuous.continuousAt.eventually (lt_mem_nhds hu.1)
  have e : (fun v : State => v 0 * pressure γ v) =ᶠ[𝓝 u]
      fun v => (γ-1) * (v 2 - (2:ℝ)⁻¹ * v 1 ^ 2) := by
    filter_upwards [hne] with v hv
    unfold pressure
    field_simp
  have h₁ := (hc 0).mul (pressure_diff hu).hasFDerivAt
  have h₂ := (((hc 2).sub (((hc 1).pow 2).const_mul (2:ℝ)⁻¹)).const_mul
    (γ-1)).congr_of_eventuallyEq e
  have h := DFunLike.congr_fun (h₁.unique h₂) w
  simp only [add_apply,smul_apply,
    sub_apply,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,
    Nat.reduceSub,pow_one] at h
  change u 0 * fderiv ℝ (pressure γ) u w + pressure γ u * w 0 =
    (γ-1) * (w 2 - 2⁻¹*(2*u 1*w 1)) at h
  linarith only [h]

theorem flux_square_one (hu : Physical γ u) (w : State) :
    let A := fderiv ℝ (flux γ) u
    A (A w) 1 = γ * pressure γ u / u 0 * w 1 := by
  intro A
  have h := pressure_row hu (A w)
  rw [(flux_rows hu w).1,(flux_rows hu w).2.2] at h
  rw [(flux_rows hu (A w)).2.1]
  have ht := hu.1
  field_simp
  linarith only [h]

theorem flux_cube (hu : Physical γ u) (w : State) :
    let A := fderiv ℝ (flux γ) u
    A (A (A w)) = (γ * pressure γ u / u 0) • A w := by
  intro A
  ext i
  rw [PiLp.smul_apply,smul_eq_mul]
  have h₀ (z : State) : A z 0 = -z 1 := (flux_rows hu z).1
  have h₂ (z : State) : A z 2 = pressure γ u*z 1 + u 1*A z 1 := (flux_rows hu z).2.2
  have h₁ (z : State) : A (A z) 1 = γ*pressure γ u/u 0*z 1 := flux_square_one hu z
  fin_cases i
  · change A (A (A w)) 0 = γ * pressure γ u / u 0 * A w 0
    rw [h₀ (A (A w)),h₁ w,h₀ w,mul_neg]
  · exact flux_square_one hu (A w)
  · change A (A (A w)) 2 = γ * pressure γ u / u 0 * A w 2
    rw [h₂ (A (A w)),h₂ w,h₁ (A w),h₁ w]
    ring

end Glass
