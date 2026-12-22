import Paper.Sections.EntropyPair
import Mathlib.Analysis.Normed.Group.Bounded

/-! Affine changes of units, §4, formula (4.1). Here a = λ and b = μ. -/
noncomputable section
open Real
namespace Glass
variable {γ a b : ℝ} {u : State}

def unitTime (a b : ℝ) := √(a/b)
def unitMap (a b z : ℝ) (u : State) : State :=
  triple (a*u 0) (√(a*b)*u 1+z) (a*b*u 2+z*√(a*b)*u 1+z^2/2)

private def rankOne (i : Fin 3) (w : State) : State →L[ℝ] State :=
  (EuclideanSpace.proj i : State →L[ℝ] ℝ).smulRight w

/-- The linear part of the change of units on conserved variables. -/
def unitLinear (a b z : ℝ) : State →L[ℝ] State :=
  a • rankOne 0 (triple 1 0 0) + √(a*b) • rankOne 1 (triple 0 1 0) +
  (a*b) • rankOne 2 (triple 0 0 1) + (z*√(a*b)) • rankOne 1 (triple 0 0 1)

theorem unitLinear_apply (a b z : ℝ) (u : State) :
    unitLinear a b z u = triple (a*u 0) (√(a*b)*u 1) (a*b*u 2+z*√(a*b)*u 1) := by
  ext i
  fin_cases i
  · change a*(u 0*1) + √(a*b)*(u 1*0) + a*b*(u 2*0) + z*√(a*b)*(u 1*0) = a*u 0
    ring
  · change a*(u 0*0) + √(a*b)*(u 1*1) + a*b*(u 2*0) + z*√(a*b)*(u 1*0) = √(a*b)*u 1
    ring
  · change a*(u 0*0) + √(a*b)*(u 1*0) + a*b*(u 2*1) + z*√(a*b)*(u 1*1) =
      a*b*u 2+z*√(a*b)*u 1
    ring

theorem unit_affine (a b z : ℝ) (u : State) :
    unitMap a b z u = unitLinear a b z u + triple 0 z (z^2/2) := by
  rw [unitLinear_apply]
  ext i
  fin_cases i
  · exact (add_zero _).symm
  · rfl
  · rfl

theorem unit_inverse (ha : 0 < a) (hb : 0 < b) (z : ℝ) (u : State) :
    unitMap a⁻¹ b⁻¹ (-z/√(a*b)) (unitMap a b z u) = u := by
  have hk := Real.sqrt_pos.2 (mul_pos ha hb)
  have hi : √(a⁻¹*b⁻¹) = (√(a*b))⁻¹ := by rw [← mul_inv, Real.sqrt_inv]
  ext i
  fin_cases i
  · change a⁻¹ * (a*u 0) = u 0
    field_simp
  · change √(a⁻¹*b⁻¹) * (√(a*b)*u 1+z) + -z/√(a*b) = u 1
    rw [hi]
    field_simp
    ring
  · change a⁻¹*b⁻¹*(a*b*u 2+z*√(a*b)*u 1+z^2/2) +
      (-z/√(a*b))*√(a⁻¹*b⁻¹)*(√(a*b)*u 1+z) + (-z/√(a*b))^2/2 = u 2
    rw [hi]
    field_simp
    rw [sq_sqrt (mul_pos ha hb).le]
    ring

theorem unit_pressure (ha : 0 < a) (hb : 0 < b) (γ z : ℝ) (u : State) :
    pressure γ (unitMap a b z u) = b * pressure γ u := by
  change (γ-1)/(a*u 0) * (a*b*u 2+z*√(a*b)*u 1+z^2/2-(√(a*b)*u 1+z)^2/2) = _
  have he : a*b*u 2+z*√(a*b)*u 1+z^2/2-(√(a*b)*u 1+z)^2/2 = a*b*(u 2-u 1^2/2) := by
    linear_combination -u 1^2/2 * (sq_sqrt (mul_pos ha hb).le)
  rw [he, pressure, ← div_div]
  simp only [div_eq_mul_inv]
  field_simp

theorem unit_physical (ha : 0 < a) (hb : 0 < b) (γ z : ℝ) (u : State) :
    Physical γ (unitMap a b z u) ↔ Physical γ u := by
  rw [Physical, Physical, unit_pressure ha hb]
  exact and_congr (mul_pos_iff_of_pos_left ha) (mul_pos_iff_of_pos_left hb)

theorem unit_log_pressure (ha : 0 < a) (hb : 0 < b) (hu : Physical γ u) (z : ℝ) :
    log (pressure γ (unitMap a b z u)) = log (pressure γ u) + log b := by
  rw [unit_pressure ha hb, log_mul hb.ne' hu.2.ne', add_comm]

theorem unit_entropy (ha : 0 < a) (hb : 0 < b) (hu : Physical γ u) (z : ℝ) :
    entropy γ (unitMap a b z u) = entropy γ u + (log b + γ * log a) := by
  change log (pressure γ (unitMap a b z u) * (a*u 0)^γ) = log (pressure γ u * u 0^γ) + _
  rw [unit_pressure ha hb, log_mul (mul_pos hb hu.2).ne'
    (rpow_pos_of_pos (mul_pos ha hu.1) _).ne', log_mul hb.ne' hu.2.ne',
    log_rpow (mul_pos ha hu.1), log_mul ha.ne' hu.1.ne',
    log_mul hu.2.ne' (rpow_pos_of_pos hu.1 _).ne', log_rpow hu.1]
  ring

theorem unit_flux (ha : 0 < a) (hb : 0 < b) (γ z : ℝ) (u : State) :
    unitTime a b • (flux γ (unitMap a b z u) - triple (-z) 0 0) =
    unitLinear a b z (flux γ u) := by
  have hk : unitTime a b * b = √(a*b) := by
    apply (sq_eq_sq₀ (mul_nonneg (sqrt_nonneg _) hb.le) (sqrt_nonneg _)).mp
    rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    field_simp
  have ht : unitTime a b * √(a*b) = a := by
    rw [← hk, ← mul_assoc, ← pow_two, unitTime, sq_sqrt (by positivity)]
    field_simp
  rw [unitLinear_apply, flux, unit_pressure ha hb]
  ext i
  fin_cases i
  · change unitTime a b * (-(√(a*b)*u 1+z) - -z) = a*(-u 1)
    linear_combination -u 1 * ht
  · change unitTime a b * (b * pressure γ u - 0) = √(a*b) * pressure γ u
    linear_combination pressure γ u * hk
  · change unitTime a b * (b * pressure γ u * (√(a*b)*u 1+z)-0) =
        a*b*(pressure γ u*u 1) + z*√(a*b)*pressure γ u
    linear_combination b * pressure γ u * u 1 * ht + z * pressure γ u * hk

def unitShift (γ : ℝ) (p : State) := -(√((γ/p 0)*(pressure γ p)⁻¹)*p 1)

def normalized (γ : ℝ) (p : State) :=
  unitMap (γ/p 0) (pressure γ p)⁻¹ (unitShift γ p)

theorem unit_normalize (hγ : 1 < γ) {p : State} (hp : Physical γ p) :
    primitive γ (normalized γ p p) = triple γ 0 1 ∧
    unitTime (γ/p 0) (pressure γ p)⁻¹ = √(γ * pressure γ p / p 0) ∧
    √(γ * pressure γ (normalized γ p p) / normalized γ p p 0) = 1 := by
  have hg : 0 < γ := by linarith
  have ht := hp.1
  have hc := hp.2
  have h0 : normalized γ p p 0 = γ := div_mul_cancel₀ γ ht.ne'
  have h1 : normalized γ p p 1 = 0 := add_neg_cancel _
  have h2 : pressure γ (normalized γ p p) = 1 := by
    rw [normalized, unit_pressure (div_pos hg ht) (inv_pos.mpr hc), inv_mul_cancel₀ hc.ne']
  refine ⟨?_, ?_, ?_⟩
  · rw [primitive, h0, h1, h2]
  · rw [unitTime, div_inv_eq_mul, div_mul_eq_mul_div]
  · rw [h0, h2, mul_one, div_self hg.ne', sqrt_one]

theorem unit_dist_le (a b z : ℝ) (u v : State) :
    dist (unitMap a b z u) (unitMap a b z v) ≤ ‖unitLinear a b z‖ * dist u v := by
  rw [unit_affine, unit_affine, dist_add_right, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact (unitLinear a b z).le_opNorm _

private theorem unitLinear_cont {K : Set State} {a b z : State → ℝ}
    (ha : ContinuousOn a K) (hb : ContinuousOn b K) (hz : ContinuousOn z K) :
    ContinuousOn (fun p => unitLinear (a p) (b p) (z p)) K := by
  unfold unitLinear
  have hk := (ha.mul hb).sqrt
  exact (((ha.smul continuousOn_const).add (hk.smul continuousOn_const)).add
    ((ha.mul hb).smul continuousOn_const)).add ((hz.mul hk).smul continuousOn_const)

/-- A single two-sided constant valid for the entire compact parameter family.
The distance comparisons hold on all of the ambient conserved state space. -/
theorem unit_uniform {K : Set State} (hK : IsCompact K) {a b z : State → ℝ}
    (ha : ContinuousOn a K) (hb : ContinuousOn b K) (hz : ContinuousOn z K)
    (hA : ∀ p ∈ K, 0 < a p) (hB : ∀ p ∈ K, 0 < b p) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K,
      1/C ≤ unitTime (a p) (b p) ∧ unitTime (a p) (b p) ≤ C ∧
      ∀ u v : State,
        dist (unitMap (a p) (b p) (z p) u) (unitMap (a p) (b p) (z p) v) ≤ C * dist u v ∧
        dist u v ≤ C * dist (unitMap (a p) (b p) (z p) u) (unitMap (a p) (b p) (z p) v) := by
  have ht : ContinuousOn (fun p => unitTime (a p) (b p)) K :=
    (ha.div hb (fun p hp => (hB p hp).ne')).sqrt
  have hT : ∀ p ∈ K, 0 < unitTime (a p) (b p) :=
    fun p hp => sqrt_pos.2 (div_pos (hA p hp) (hB p hp))
  have hi := unitLinear_cont (ha.inv₀ (fun p hp => (hA p hp).ne'))
    (hb.inv₀ (fun p hp => (hB p hp).ne'))
    (hz.neg.div (ha.mul hb).sqrt (fun p hp => (sqrt_pos.2 (mul_pos (hA p hp) (hB p hp))).ne'))
  obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn (unitLinear_cont ha hb hz)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hi
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn ht
  obtain ⟨E,hE⟩ := hK.exists_bound_of_continuousOn (ht.inv₀ (fun p hp => (hT p hp).ne'))
  let C := 1+|L|+|M|+|D|+|E|
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro p hp
  have t := hT p hp
  refine ⟨?_, ?_, ?_⟩
  · have he : (unitTime (a p) (b p))⁻¹ ≤ E := by
      simpa [Real.norm_eq_abs, abs_of_pos t] using hE p hp
    rw [one_div, inv_le_comm₀ hC t]
    exact he.trans (by unfold C; linarith [le_abs_self E, abs_nonneg L, abs_nonneg M, abs_nonneg D])
  · have hd : unitTime (a p) (b p) ≤ D := by
      simpa [Real.norm_eq_abs, abs_of_pos t] using hD p hp
    exact hd.trans (by unfold C; linarith [le_abs_self D, abs_nonneg L, abs_nonneg M, abs_nonneg E])
  intro u v
  constructor
  · exact (unit_dist_le _ _ _ _ _).trans (mul_le_mul_of_nonneg_right
      ((hL p hp).trans (show L ≤ C by unfold C; linarith [le_abs_self L, abs_nonneg M, abs_nonneg D, abs_nonneg E])) dist_nonneg)
  · have hm := unit_dist_le (a p)⁻¹ (b p)⁻¹ (-z p/√(a p*b p))
      (unitMap (a p) (b p) (z p) u) (unitMap (a p) (b p) (z p) v)
    rw [unit_inverse (hA p hp) (hB p hp), unit_inverse (hA p hp) (hB p hp)] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right
      ((hM p hp).trans (show M ≤ C by unfold C; linarith [le_abs_self M, abs_nonneg L, abs_nonneg D, abs_nonneg E])) dist_nonneg)

theorem normalize_uniform (hγ : 1 < γ) {K : Set State} (hK : IsCompact K)
    (hp : ∀ p ∈ K, Physical γ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K,
      1/C ≤ unitTime (γ/p 0) (pressure γ p)⁻¹ ∧ unitTime (γ/p 0) (pressure γ p)⁻¹ ≤ C ∧
      ∀ u v : State, dist (normalized γ p u) (normalized γ p v) ≤ C * dist u v ∧
        dist u v ≤ C * dist (normalized γ p u) (normalized γ p v) := by
  have hg : 0 < γ := by linarith
  have coord (i : Fin 3) : ContinuousOn (fun p : State => p i) K :=
    (EuclideanSpace.proj i : State →L[ℝ] ℝ).continuous.continuousOn
  have hP : ContinuousOn (pressure γ) K :=
    fun p h => (pressure_diff (hp p h)).continuousAt.continuousWithinAt
  have ha := (continuousOn_const (c := γ)).div (coord 0) (fun p h => (hp p h).1.ne')
  have hb := hP.inv₀ (fun p h => (hp p h).2.ne')
  exact unit_uniform hK ha hb (((ha.mul hb).sqrt.mul (coord 1)).neg)
    (fun p h => div_pos hg (hp p h).1) (fun p h => inv_pos.mpr (hp p h).2)


theorem unit_entropy_order (ha : 0 < a) (hb : 0 < b) {v : State}
    (hu : Physical γ u) (hv : Physical γ v) (z : ℝ) :
    entropy γ (unitMap a b z u) ≤ entropy γ (unitMap a b z v) ↔
    entropy γ u ≤ entropy γ v := by
  rw [unit_entropy ha hb hu, unit_entropy ha hb hv, add_le_add_iff_right]

/-- Shock and contact jump conditions after rescaling physical time. -/
theorem unit_jump (ha : 0 < a) (hb : 0 < b) (z : ℝ) {v : State} {s : ℝ}
    (hr : s • (v-u) = flux γ v - flux γ u) :
    (s / unitTime a b) • (unitMap a b z v - unitMap a b z u) =
      flux γ (unitMap a b z v) - flux γ (unitMap a b z u) := by
  have ht : 0 < unitTime a b := sqrt_pos.2 (div_pos ha hb)
  apply smul_right_injective _ ht.ne'
  have hd : unitMap a b z v - unitMap a b z u = unitLinear a b z (v-u) := by
    rw [unit_affine, unit_affine, add_sub_add_right_eq_sub, map_sub]
  dsimp only
  rw [smul_smul, mul_div_cancel₀ _ ht.ne', hd, ← map_smul, hr, map_sub,
    ← unit_flux ha hb, ← unit_flux ha hb, ← smul_sub, sub_sub_sub_cancel_right]

end Glass
