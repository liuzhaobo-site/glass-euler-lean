import Paper.Sections.RelativeFlux
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv

/-! Entropy inequalities for Hugoniot curves in both spatial orientations. -/

namespace Glass

theorem convex_entropy_tangent {γ : ℝ} (hg : 1 < γ) {p v : State}
    (hp : Physical γ p) (hv : Physical γ v) {E Q : State → ℝ}
    (hq : EntropyPair γ E Q) :
    E v - E p ≤ fderiv ℝ E v (v - p) := by
  let a : ℝ →ᵃ[ℝ] State := AffineMap.lineMap p v
  have hc := hq.2.2.1.comp_affineMap a
  have h₀ : a 0 = p := AffineMap.lineMap_apply_zero _ _
  have h₁ : a 1 = v := AffineMap.lineMap_apply_one _ _
  have hd : DifferentiableAt ℝ E v :=
    (hq.1.contDiffAt ((physical_open hg).mem_nhds hv)).differentiableAt (by simp)
  have ha : HasDerivAt a (v-p) 1 := AffineMap.hasDerivAt_lineMap
  have h := hc.slope_le_of_hasDerivAt
    (show Physical γ (a 0) by rwa [h₀]) (show Physical γ (a 1) by rwa [h₁])
    zero_lt_one (hd.hasFDerivAt.comp_hasDerivAt_of_eq 1 ha h₁.symm)
  simpa only [slope_def_field, Function.comp_apply, h₀, h₁, sub_zero, div_one] using h

/-- Differentiating the Rankine–Hugoniot identity cancels the terms
involving the derivative of the state along the Hugoniot curve. -/
theorem shock_entropy_deriv {γ : ℝ} (hg : 1 < γ) {p : State}
    {u : ℝ → State} {s : ℝ → ℝ} (hu : Differentiable ℝ u) (hs : Differentiable ℝ s)
    (hv : ∀ b, Physical γ (u b))
    (hr : ∀ b, flux γ (u b) - flux γ p = s b • (u b - p))
    {E Q : State → ℝ} (hq : EntropyPair γ E Q) (x : ℝ) :
    HasDerivAt (fun b => Q (u b) - Q p - s b * (E (u b) - E p))
      (deriv s x * (fderiv ℝ E (u x) (u x - p) - (E (u x) - E p))) x := by
  have hd := (hu x).hasDerivAt
  have ht := (hs x).hasDerivAt
  have hF : HasDerivAt (fun b => flux γ (u b) - flux γ p)
      (fderiv ℝ (flux γ) (u x) (deriv u x)) x :=
    ((flux_diff (hv x)).hasFDerivAt.comp_hasDerivAt x hd).sub_const _
  rw [funext hr] at hF
  have hRH := hF.unique (ht.smul (hd.sub_const p))
  have hE := (hq.1.contDiffAt ((physical_open hg).mem_nhds (hv x))).differentiableAt (by simp)
  have hQ := (hq.2.1.contDiffAt ((physical_open hg).mem_nhds (hv x))).differentiableAt (by simp)
  have he := (hE.hasFDerivAt.comp_hasDerivAt x hd).sub_const (E p)
  have hq' := (hQ.hasFDerivAt.comp_hasDerivAt x hd).sub_const (Q p)
  rw [hq.2.2.2 _ (hv x), ContinuousLinearMap.comp_apply, hRH, map_add,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hq'
  convert hq'.sub (ht.mul he) using 1
  · rfl
  simp only [Function.comp_apply]
  ring

/-- For a nondecreasing speed and nonnegative strength take u(b) as the
left state and p as the right state. This is [Q] ≤ s[E] with right-minus-left
spatial jumps, equivalently a nonnegative coefficient in the weak test. -/
theorem shock_entropy {γ : ℝ} (hg : 1 < γ) {p : State} (hp : Physical γ p)
    {u : ℝ → State} {s : ℝ → ℝ} (hu : Differentiable ℝ u) (hs : Differentiable ℝ s)
    (hm : Monotone s) (h₀ : u 0 = p) (hv : ∀ b, Physical γ (u b))
    (hr : ∀ b, flux γ (u b) - flux γ p = s b • (u b - p))
    {E Q : State → ℝ} (hq : EntropyPair γ E Q) {b : ℝ} (hb : 0 ≤ b) :
    s b * (E (u b) - E p) ≤ Q (u b) - Q p := by
  let D (x : ℝ) := Q (u x) - Q p - s x * (E (u x) - E p)
  have hder := shock_entropy_deriv hg hu hs hv hr hq
  have hmono : Monotone D := by
    refine monotone_of_deriv_nonneg (fun x => (hder x).differentiableAt) ?_
    intro x
    unfold D
    rw [(hder x).deriv]
    exact mul_nonneg hm.deriv_nonneg (sub_nonneg.mpr (convex_entropy_tangent hg hp (hv x) hq))
  have hzero : D 0 = 0 := by simp [D,h₀]
  exact sub_nonneg.mp (hzero.symm.trans_le (hmono hb))

/-- For a nonincreasing speed take p as the left state and u(b) as
the right state. -/
theorem shock_entropy_antitone {γ : ℝ} (hg : 1 < γ) {p : State} (hp : Physical γ p)
    {u : ℝ → State} {s : ℝ → ℝ} (hu : Differentiable ℝ u) (hs : Differentiable ℝ s)
    (hm : Antitone s) (h₀ : u 0 = p) (hv : ∀ b, Physical γ (u b))
    (hr : ∀ b, flux γ (u b) - flux γ p = s b • (u b - p))
    {E Q : State → ℝ} (hq : EntropyPair γ E Q) {b : ℝ} (hb : 0 ≤ b) :
    Q (u b) - Q p ≤ s b * (E (u b) - E p) := by
  let D (x : ℝ) := Q (u x) - Q p - s x * (E (u x) - E p)
  have hder := shock_entropy_deriv hg hu hs hv hr hq
  have hmono : Antitone D := by
    refine antitone_of_deriv_nonpos (fun x => (hder x).differentiableAt) ?_
    intro x
    unfold D
    rw [(hder x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg hm.deriv_nonpos
      (sub_nonneg.mpr (convex_entropy_tangent hg hp (hv x) hq))
  have hzero : D 0 = 0 := by simp [D,h₀]
  exact sub_nonpos.mp ((hmono hb).trans_eq hzero)

end Glass
