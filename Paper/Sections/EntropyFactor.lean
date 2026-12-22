import Paper.Sections.EntropyChart
import Paper.Sections.Characteristics
import Paper.Sections.Charts
import Mathlib.Analysis.Calculus.MeanValue

/-! Once the entropy flux is affine in the Euler flux, the nonlinear
part of the entropy is constant on each whole thermodynamic level set.
The parameters q = log P and v range over the whole plane for fixed S. -/
noncomputable section
open Real Filter
open scoped Topology ContDiff
namespace Glass
variable {γ : ℝ} {E Q : State → ℝ}

/-- Every isentropic tangent belongs to the image of the flux derivative. -/
theorem isentropic_tangent_image (hg : 1 < γ) (q v S a b : ℝ) :
    fderiv ℝ (flux γ) (gasState γ q v S)
      (gasTangent γ q v S (b/exp q) (gasTau γ q S*a/γ) 0) =
      gasTangent γ q v S a b 0 := by
  rw [flux_tangent hg,mul_div_cancel₀ _ (exp_pos q).ne']
  unfold gasTangent
  dsimp only
  congr 1
  · ring
  · have h₀ := zero_lt_one.trans hg
    have h₁ := sub_pos.mpr hg
    field_simp
    ring

private theorem entropy_residual_flux (hg : 1 < γ) (hq : EntropyPair γ E Q)
    (L : State →L[ℝ] ℝ) (D : ℝ) (hf : ∀ u, Physical γ u → Q u = L (flux γ u) + D)
    {u : State} (hu : Physical γ u) (w : State) :
    (fderiv ℝ E u - L) (fderiv ℝ (flux γ) u w) = 0 := by
  have hl : Q =ᶠ[𝓝 u] fun z => L (flux γ z) + D := by
    filter_upwards [(physical_open hg).mem_nhds hu] with z hz
    exact hf z hz
  have h := (L.hasFDerivAt.comp u (flux_diff hu).hasFDerivAt).add_const D
  have hd := (h.congr_of_eventuallyEq hl).fderiv
  rw [hq.2.2.2 _ hu] at hd
  exact sub_eq_zero.mpr (DFunLike.congr_fun hd w)

/-- A single path varies both log pressure and velocity, keeping entropy fixed. -/
theorem entropy_residual_isentrope (hg : 1 < γ) (hq : EntropyPair γ E Q)
    (L : State →L[ℝ] ℝ) (D : ℝ) (hf : ∀ u, Physical γ u → Q u = L (flux γ u) + D)
    (q v S : ℝ) :
    E (gasState γ q v S) - L (gasState γ q v S) =
      E (gasState γ 0 0 S) - L (gasState γ 0 0 S) := by
  let U := fun t : ℝ => gasState γ (q*t) (v*t) S
  let f := fun t => E (U t) - L (U t)
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    have hu : Physical γ (U t) := gasState_physical hg _ _ _
    have he := (hq.1.contDiffAt ((physical_open hg).mem_nhds hu)).differentiableAt (by simp)
    have du := gasState_deriv (hasDerivAt_const_mul q) (hasDerivAt_const_mul v)
      (hasDerivAt_const t S) γ
    have hh := (he.hasFDerivAt.sub L.hasFDerivAt).comp_hasDerivAt t du
    have hz := entropy_residual_flux hg hq L D hf hu
      (gasTangent γ (q*t) (v*t) S (v/exp (q*t)) (gasTau γ (q*t) S*q/γ) 0)
    unfold U at hz
    rw [isentropic_tangent_image hg] at hz
    rw [hz] at hh
    exact hh
  have eq := is_const_of_deriv_eq_zero (f := f) (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 1 0
  simpa only [f,U,mul_one,mul_zero] using eq

theorem entropy_factor_smooth (hg : 1 < γ) (hq : EntropyPair γ E Q)
    (A B C D : ℝ)
    (hf : ∀ u, Physical γ u → Q u = A * flux γ u 0 + B * flux γ u 1 + C * flux γ u 2 + D) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
      ∀ u, Physical γ u → E u = A * u 0 + B * u 1 + C * u 2 + g (entropy γ u) := by
  let L : State →L[ℝ] ℝ := A • (EuclideanSpace.proj 0 : State →L[ℝ] ℝ) +
    B • EuclideanSpace.proj 1 + C • EuclideanSpace.proj 2
  let W := fun S => gasState γ 0 0 S
  refine ⟨fun S => E (W S) - L (W S),?_,?_⟩
  · have hw : ContDiff ℝ ∞ W := by
      change ContDiff ℝ ∞ (conserved γ ∘ (fun S => triple (gasTau γ 0 S) 0 (exp 0)))
      apply (conserved_smooth γ).comp
      apply (contDiff_piLp _).mpr
      intro i
      fin_cases i
      · change ContDiff ℝ ∞ (fun S => gasTau γ 0 S)
        simp only [gasTau,div_eq_mul_inv]
        fun_prop
      · exact contDiff_const
      · exact contDiff_const
    apply contDiff_iff_contDiffAt.mpr
    intro S
    have hs : Physical γ (W S) := gasState_physical hg _ _ _
    exact ((hq.1.contDiffAt ((physical_open hg).mem_nhds hs)).comp S hw.contDiffAt).sub
      (L.contDiff.comp hw).contDiffAt
  · intro u hu
    have h := entropy_residual_isentrope hg hq L D hf (log (pressure γ u)) (u 1) (entropy γ u)
    rw [gasState_surj hg hu] at h
    change E u = L u + (E (W (entropy γ u)) - L (W (entropy γ u)))
    exact (sub_eq_iff_eq_add'.mp h)

theorem entropy_factor (hg : 1 < γ) (hq : EntropyPair γ E Q) (A B C D : ℝ)
    (hf : ∀ u, Physical γ u → Q u = A * flux γ u 0 + B * flux γ u 1 + C * flux γ u 2 + D) :
    ∃ g : ℝ → ℝ, ∀ u, Physical γ u →
      E u = A * u 0 + B * u 1 + C * u 2 + g (entropy γ u) := by
  obtain ⟨g,_,h⟩ := entropy_factor_smooth hg hq A B C D hf
  exact ⟨g,h⟩

end Glass
