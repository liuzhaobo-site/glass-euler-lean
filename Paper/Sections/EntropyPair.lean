import Paper.Defs.Euler
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination

/-! §3.2. The thermodynamic entropy in conserved coordinates. -/

noncomputable section
open Real Set Filter
open scoped Topology ContDiff
namespace Glass

def internalEnergy (u : State) := u 2 - (2 : ℝ)⁻¹ * u 1 ^ 2

variable {γ : ℝ} {u v : State}

theorem pressure_internal (γ : ℝ) (u : State) :
    pressure γ u = (γ - 1) / u 0 * internalEnergy u := by
  simp only [pressure, internalEnergy, div_eq_inv_mul]

theorem physical_internal (hγ : 1 < γ) :
    Physical γ u ↔ 0 < u 0 ∧ 0 < internalEnergy u := by
  unfold Physical
  rw [pressure_internal]
  exact and_congr_right fun h => mul_pos_iff_of_pos_left (div_pos (sub_pos.mpr hγ) h)

theorem entropy_log (hγ : 1 < γ) (hu : Physical γ u) :
    entropy γ u = log (γ - 1) + (γ - 1) * log (u 0) + log (internalEnergy u) := by
  have hg := sub_pos.mpr hγ
  have hi := ((physical_internal hγ).mp hu).2
  change log (pressure γ u * u 0 ^ γ) = _
  rw [log_mul hu.2.ne' (rpow_pos_of_pos hu.1 γ).ne', log_rpow hu.1,
    pressure_internal, log_mul (div_pos hg hu.1).ne' hi.ne', log_div hg.ne' hu.1.ne']
  ring

private theorem internal_combo {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (u v : State) :
    a * internalEnergy u + b * internalEnergy v ≤ internalEnergy (a • u + b • v) := by
  have hsq : (a * u 1 + b * v 1) ^ 2 ≤ a * (u 1) ^ 2 + b * (v 1) ^ 2 := by
    have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u 1 - v 1))
    linear_combination h + (a * (u 1) ^ 2 + b * (v 1) ^ 2) * hab
  change a * (u 2 - 2⁻¹ * u 1 ^ 2) + b * (v 2 - 2⁻¹ * v 1 ^ 2) ≤
    a * u 2 + b * v 2 - 2⁻¹ * (a * u 1 + b * v 1) ^ 2
  linarith only [hsq]

theorem physical_convex (hγ : 1 < γ) : Convex ℝ {u | Physical γ u} := by
  intro u hu v hv a b ha hb hab
  obtain ⟨ht, he⟩ := (physical_internal hγ).mp hu
  obtain ⟨ht', he'⟩ := (physical_internal hγ).mp hv
  apply (physical_internal hγ).mpr
  exact ⟨convex_Ioi (0 : ℝ) ht ht' ha hb hab,
    lt_of_lt_of_le (convex_Ioi (0 : ℝ) he he' ha hb hab) (internal_combo ha hb hab u v)⟩

theorem neg_entropy_convex (hγ : 1 < γ) :
    ConvexOn ℝ {u | Physical γ u} (fun u => -entropy γ u) := by
  refine ⟨physical_convex hγ, ?_⟩
  intro u hu v hv a b ha hb hab
  have hw := physical_convex hγ hu hv ha hb hab
  obtain ⟨ht, he⟩ := (physical_internal hγ).mp hu
  obtain ⟨ht', he'⟩ := (physical_internal hγ).mp hv
  have hτ : a * log (u 0) + b * log (v 0) ≤ log ((a • u + b • v) 0) :=
    strictConcaveOn_log_Ioi.concaveOn.2 ht ht' ha hb hab
  have hi : a * log (internalEnergy u) + b * log (internalEnergy v) ≤
      log (internalEnergy (a • u + b • v)) :=
    (strictConcaveOn_log_Ioi.concaveOn.2 he he' ha hb hab).trans
      (log_le_log (convex_Ioi (0 : ℝ) he he' ha hb hab) (internal_combo ha hb hab u v))
  simp only [entropy_log hγ hw, entropy_log hγ hu, entropy_log hγ hv, smul_eq_mul]
  linarith only [hi, mul_le_mul_of_nonneg_left hτ (sub_pos.mpr hγ).le,
    congrArg (fun x => x * log (γ - 1)) hab]

private abbrev coord (i : Fin 3) : State →L[ℝ] ℝ := EuclideanSpace.proj i

theorem internal_smooth : ContDiff ℝ ∞ internalEnergy :=
  (coord 2).contDiff.sub (contDiff_const.mul ((coord 1).contDiff.pow 2))

theorem entropy_smooth (hγ : 1 < γ) :
    ContDiffOn ℝ ∞ (entropy γ) {u | Physical γ u} := by
  have ht : ContDiffOn ℝ ∞ (fun u : State => log (u 0)) {u | Physical γ u} :=
    (coord 0).contDiff.contDiffOn.log fun _ h => h.1.ne'
  have hi : ContDiffOn ℝ ∞ (fun u => log (internalEnergy u)) {u | Physical γ u} :=
    internal_smooth.contDiffOn.log fun _ h => ((physical_internal hγ).mp h).2.ne'
  exact ((contDiffOn_const (c := log (γ - 1))).add
    ((contDiffOn_const (c := γ - 1)).mul ht)).add hi |>.congr (fun _ h => entropy_log hγ h)

theorem entropy_fderiv_apply (hγ : 1 < γ) (hu : Physical γ u) (w : State) :
    fderiv ℝ (entropy γ) u w =
      (γ - 1) * (u 0)⁻¹ * w 0 + (internalEnergy u)⁻¹ * (w 2 - u 1 * w 1) := by
  have hi := ((physical_internal hγ).mp hu).2
  have ht : ∀ᶠ v : State in 𝓝 u, 0 < v 0 :=
    (coord 0).continuous.continuousAt.eventually (lt_mem_nhds hu.1)
  have he : ∀ᶠ v : State in 𝓝 u, 0 < internalEnergy v :=
    internal_smooth.continuous.continuousAt.eventually (lt_mem_nhds hi)
  have hloc : entropy γ =ᶠ[𝓝 u] fun v =>
      log (γ - 1) + (γ - 1) * log (v 0) + log (internalEnergy v) := by
    filter_upwards [ht, he] with v hv hv'
    exact entropy_log hγ ((physical_internal hγ).mpr ⟨hv, hv'⟩)
  have hc (i : Fin 3) : HasFDerivAt (fun v : State => v i) (coord i) u :=
    (coord i).hasFDerivAt
  have hd := ((hc 0).log hu.1.ne').const_mul (γ - 1)
  have hdi := ((hc 2).sub (((hc 1).pow 2).const_mul (2 : ℝ)⁻¹)).log hi.ne'
  have hf := ((hd.const_add (log (γ - 1))).add hdi).congr_of_eventuallyEq hloc
  rw [hf.fderiv]
  simp only [add_apply, smul_apply,
    sub_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.reduceSub, pow_one]
  change (γ - 1) * ((u 0)⁻¹ * w 0) + (internalEnergy u)⁻¹ *
    (w 2 - 2⁻¹ * (2 * u 1 * w 1)) = _
  ring

theorem pressure_diff (hu : Physical γ u) : DifferentiableAt ℝ (pressure γ) u := by
  have hp : pressure γ = fun v : State => (γ - 1) / v 0 * internalEnergy v :=
    funext (pressure_internal γ)
  rw [hp]
  have hd : DifferentiableAt ℝ (fun v : State => v 0) u := (coord 0).differentiableAt
  have hk : DifferentiableAt ℝ (fun _ : State => γ - 1) u := differentiableAt_const _
  simp only [div_eq_mul_inv]
  exact (hk.mul (hd.inv hu.1.ne')).mul
    (internal_smooth.differentiable (by simp) u)

theorem flux_diff (hu : Physical γ u) : DifferentiableAt ℝ (flux γ) u := by
  apply (differentiableAt_piLp _).mpr
  intro i
  fin_cases i
  · exact (coord 1).differentiableAt.neg
  · exact pressure_diff hu
  · exact (pressure_diff hu).mul (coord 1).differentiableAt

theorem entropy_flux_zero (hγ : 1 < γ) (hu : Physical γ u) :
    (fderiv ℝ (entropy γ) u).comp (fderiv ℝ (flux γ) u) = 0 := by
  have hD := (flux_diff hu).hasFDerivAt
  have hp := (pressure_diff hu).hasFDerivAt
  have hv : HasFDerivAt (fun v : State => v 1) (coord 1) u := (coord 1).hasFDerivAt
  have h₀ := ((coord 0).hasFDerivAt.comp u hD).unique hv.neg
  have h₁ := ((coord 1).hasFDerivAt.comp u hD).unique hp
  have h₂ := ((coord 2).hasFDerivAt.comp u hD).unique (hp.mul hv)
  ext w
  have h₀' : fderiv ℝ (flux γ) u w 0 = -w 1 := DFunLike.congr_fun h₀ w
  have h₁' : fderiv ℝ (flux γ) u w 1 = fderiv ℝ (pressure γ) u w :=
    DFunLike.congr_fun h₁ w
  have h₂' : fderiv ℝ (flux γ) u w 2 =
      pressure γ u * w 1 + u 1 * fderiv ℝ (pressure γ) u w := DFunLike.congr_fun h₂ w
  rw [ContinuousLinearMap.comp_apply, entropy_fderiv_apply hγ hu, h₀', h₁', h₂',
    add_sub_cancel_right, pressure_internal, zero_apply]
  have hi := ((physical_internal hγ).mp hu).2
  have ht := hu.1
  field_simp
  ring

theorem neg_entropy_pair (hγ : 1 < γ) :
    EntropyPair γ (fun u => -entropy γ u) (fun _ => 0) := by
  refine ⟨(entropy_smooth hγ).neg, contDiffOn_const, neg_entropy_convex hγ, ?_⟩
  intro u hu
  change fderiv ℝ (fun _ : State => (0 : ℝ)) u =
    (fderiv ℝ (-entropy γ) u).comp (fderiv ℝ (flux γ) u)
  rw [fderiv_const_apply, fderiv_neg, ContinuousLinearMap.neg_comp,
    entropy_flux_zero hγ hu, neg_zero]

open MeasureTheory

/-- Nonnegative entropy production in the open strip, in distributions. -/
theorem entropy_distribution {L T : ℝ} {U : Path} (hγ : 1 < γ)
    (hU : Admissible γ L T U) {φ : Test} (hφ : IsTest L T φ) (hpos : ∀ z, 0 ≤ φ z) :
    (∫ z in strip L T, entropy γ (U z.1 z.2) * fderiv ℝ φ z (1, 0)) ≤ 0 := by
  have h := hU.2.2.2 _ _ (neg_entropy_pair hγ) φ hφ hpos
  simpa only [weak, zero_mul, add_zero, neg_mul, integral_neg, neg_nonneg] using h

end Glass
