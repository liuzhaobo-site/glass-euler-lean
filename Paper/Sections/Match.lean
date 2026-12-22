import Paper.Basic.Shock
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel

/-! §6.1, p. 8. The finite-dimensional matching calculation uses the true ℓ¹ norm.
There are n + 1 middle-half means, and n independent adjacent differences. -/
noncomputable section
namespace Glass
open Real

abbrev Strengths (n : ℕ) := PiLp 1 (fun _ : Fin n => ℝ)
abbrev CellMeans (n : ℕ) := Fin (n+1) → ℝ
variable {n j : ℕ} {r γ b : ℝ}

theorem strengths_norm (a : Strengths n) : ‖a‖ = ∑ i, |a i| := by
  simp only [PiLp.norm_eq_of_L1, Real.norm_eq_abs]

def radial (r : ℝ) (a : Strengths n) : Strengths n := (r / max r ‖a‖) • a

theorem radial_continuous (hr : 0 < r) : Continuous (radial (n := n) r) :=
  (continuous_const.div (continuous_const.max continuous_norm)
    (fun _ => (hr.trans_le (le_max_left _ _)).ne')).smul continuous_id

theorem radial_id (hr : 0 < r) {a : Strengths n} (ha : ‖a‖ ≤ r) :
    radial r a = a := by
  rw [radial, max_eq_left ha, div_self hr.ne', one_smul]

theorem radial_norm (hr : 0 < r) (a : Strengths n) :
    ‖radial r a‖ = min r ‖a‖ := by
  rcases le_total ‖a‖ r with ha | ha
  · rw [radial_id hr ha, min_eq_right ha]
  · have h := hr.trans_le ha
    rw [radial, max_eq_right ha, norm_smul, Real.norm_of_nonneg (div_pos hr h).le,
      div_mul_cancel₀ _ h.ne', min_eq_left ha]

theorem radial_mem (hr : 0 < r) (a : Strengths n) :
    radial r a ∈ Metric.closedBall (0 : Strengths n) r := by
  rw [Metric.mem_closedBall, dist_zero_right, radial_norm hr]
  exact min_le_left _ _

def adjacent (z : CellMeans n) : Strengths n :=
  WithLp.toLp 1 fun i : Fin n => z i.succ - z i.castSucc

theorem adjacent_continuous : Continuous (adjacent (n := n)) := by
  unfold adjacent
  exact (PiLp.continuous_toLp 1 (fun _ : Fin n => ℝ)).comp (continuous_pi
    (fun i => (continuous_apply i.succ).sub (continuous_apply i.castSucc)))

theorem adjacent_eq_iff (u v : CellMeans n) :
    adjacent u = adjacent v ↔ ∃ c : ℝ, ∀ i, u i = v i + c := by
  constructor
  · intro he
    refine ⟨u 0 - v 0, ?_⟩
    intro i
    induction i using Fin.induction with
    | zero => ring
    | succ k ih =>
      have hk := congrArg (fun x : Strengths n => x k) he
      change u k.succ - u k.castSucc = v k.succ - v k.castSucc at hk
      linarith
  · rintro ⟨c,h⟩
    ext i
    change u i.succ - u i.castSucc = v i.succ - v i.castSucc
    rw [h, h]
    ring

def beforeProjection (γ b : ℝ) (j : ℕ) (a : Strengths n) (star out : CellMeans n) :
    Strengths n :=
  a + ((j:ℝ) * deriv (jump γ) b)⁻¹ • (adjacent star - adjacent out)

/-- Continuity in the amplitude vector and both lists of means for fixed b and j. -/
theorem match_continuous {X : Type*} [TopologicalSpace X] (hr : 0 < r)
    {a : X → Strengths n} {s o : X → CellMeans n}
    (ha : Continuous a) (hs : Continuous s) (ho : Continuous o) :
    Continuous (fun x => radial r (beforeProjection γ b j (a x) (s x) (o x))) :=
  (radial_continuous hr).comp (ha.add
    (((adjacent_continuous.comp hs).sub (adjacent_continuous.comp ho)).const_smul
      (((j:ℝ) * deriv (jump γ) b)⁻¹)))

theorem match_fixed {a : Strengths n} {star out : CellMeans n}
    (hg : 1 < γ) (hj : 0 < j) (hb : 0 < b)
    (hfix : a = radial r (beforeProjection γ b j a star out))
    (hpre : ‖beforeProjection γ b j a star out‖ < r) :
    adjacent star = adjacent out ∧ (∃ c : ℝ, ∀ i, star i = out i + c) := by
  have hr := (norm_nonneg _).trans_lt hpre
  rw [radial_id hr hpre.le, beforeProjection] at hfix
  have hp : 0 < (j:ℝ) * deriv (jump γ) b :=
    mul_pos (by exact_mod_cast hj) (jump_deriv_pos hg hb.ne')
  have hz := add_left_cancel (hfix.symm.trans (add_zero a).symm)
  have he := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (inv_ne_zero hp.ne'))
  exact ⟨he, (adjacent_eq_iff _ _).mp he⟩


/-- Add up the signed forward-pair errors before applying the radial retraction. -/
theorem match_error {a : Strengths n} {star out : CellMeans n}
    {pulses : Fin j → Strengths n} {E R : ℝ}
    (hg : 1 < γ) (hj : 0 < j) (hb : 0 < b)
    (hp : ∀ i, ‖pulses i - deriv (jump γ) b • a‖ ≤ E)
    (hrest : ‖(adjacent out - adjacent star) - ∑ i, pulses i‖ ≤ R) :
    ((j:ℝ) * deriv (jump γ) b) * ‖beforeProjection γ b j a star out‖ ≤ j * E + R := by
  let k := (j:ℝ) * deriv (jump γ) b
  have hk : 0 < k := mul_pos (by exact_mod_cast hj) (jump_deriv_pos hg hb.ne')
  have hp' : ‖(∑ i, pulses i) - k • a‖ ≤ (j:ℝ) * E := by
    have h := (norm_sum_le Finset.univ
      (fun i => pulses i - deriv (jump γ) b • a)).trans
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i))
    simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, k, mul_smul, Nat.cast_smul_eq_nsmul] using h
  have heq : k • beforeProjection γ b j a star out =
      -((∑ i, pulses i) - k • a) - ((adjacent out - adjacent star) - ∑ i, pulses i) := by
    change k • (a + k⁻¹ • (adjacent star - adjacent out)) = _
    rw [smul_add, smul_inv_smul₀ hk.ne']
    abel
  change k * _ ≤ _
  rw [← Real.norm_of_nonneg hk.le, ← norm_smul, heq]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_neg _).trans_le hp') hrest)

/-- The smallness condition is explicit and independent of j, n and b.
V represents the spatial variation of W. The two inputs are the error per
pair and the remaining initial, reverse-profile, pass and final-shock errors. -/
theorem preprojection_lt {a : Strengths n} {star out : CellMeans n}
    {pulses : Fin j → Strengths n} {c C D V : ℝ}
    (hg : 1 < γ) (hj : 0 < j) (hb : 0 < b) (hbc : b ≤ c) (hc : c ≤ 1/2)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hsmall : C * (3+D) * √c < shockCoeff γ / 4)
    (hV : V ≤ D * j * b^3)
    (hp : ∀ i, ‖pulses i - deriv (jump γ) b • a‖ ≤ C * c * b^3)
    (hrest : ‖(adjacent out - adjacent star) - ∑ i, pulses i‖ ≤
      C * (c*j*b^3 + b^6 + b^2*V)) :
    ‖beforeProjection γ b j a star out‖ < √c * b := by
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hj0 : 0 < (j:ℝ) := by exact_mod_cast hj
  have hc0 := hb.trans_le hbc
  have hb1 : b ≤ 1 := by linarith
  have hb2 : b^2 ≤ c := (pow_le_of_le_one hb.le hb1 (by decide : (2:ℕ) ≠ 0)).trans hbc
  have hb3 : b^3 ≤ c := (pow_le_of_le_one hb.le hb1 (by decide : (3:ℕ) ≠ 0)).trans hbc
  have h6 : b^6 ≤ c*j*b^3 := by
    rw [show b^6 = b^3*b^3 by ring]
    exact mul_le_mul_of_nonneg_right (hb3.trans (le_mul_of_one_le_right hc0.le hj')) (by positivity)
  have hV' : b^2 * V ≤ c * (D * j * b^3) :=
    (mul_le_mul_of_nonneg_left hV (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hb2 (by positivity))
  have hkp : 0 < (j:ℝ) * deriv (jump γ) b := mul_pos hj0 (jump_deriv_pos hg hb.ne')
  apply lt_of_mul_lt_mul_left _ hkp.le
  refine (match_error hg hj hb hp hrest).trans_lt ?_
  calc
    _ ≤ (j:ℝ) * (C*c*b^3) + C * (c*j*b^3 + c*j*b^3 + c*(D*j*b^3)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl h6) hV') hC)
    _ = C * (3+D) * √c * (√c * j * b^3) := by
      rw [show C * (3+D) * √c * (√c * j * b^3) =
        C * (3+D) * (√c)^2 * j * b^3 by ring, Real.sq_sqrt hc0.le]
      ring
    _ < shockCoeff γ / 4 * (√c * j * b^3) := mul_lt_mul_of_pos_right hsmall (by positivity)
    _ = (j:ℝ) * (shockCoeff γ / 4 * b^2) * (√c * b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (jump_deriv_bounds hg hb.le (hbc.trans hc)).1 hj0.le)
      (by positivity)


theorem matching_ball (n : ℕ) (hr : 0 < r) :
    FiniteDimensional ℝ (Strengths n) ∧
    (Metric.closedBall (0 : Strengths n) r).Nonempty ∧
    IsCompact (Metric.closedBall (0 : Strengths n) r) ∧
    Convex ℝ (Metric.closedBall (0 : Strengths n) r) := by
  have hfin : FiniteDimensional ℝ (Strengths n) :=
    (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin n => ℝ)).symm.toLinearEquiv.finiteDimensional
  exact ⟨hfin, ⟨0,Metric.mem_closedBall_self hr.le⟩, isCompact_closedBall _ _, convex_closedBall _ _⟩

open Filter Topology in
theorem matching_cutoff (hg : 1 < γ) (C D : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ, 0 < c → c ≤ δ →
      c ≤ 1/2 ∧ C * (3+D) * √c < shockCoeff γ / 4 := by
  have h : ContinuousAt (fun c => C * (3+D) * √c) 0 :=
    continuousAt_const.mul Real.continuous_sqrt.continuousAt
  have h0 : C * (3+D) * √(0 : ℝ) < shockCoeff γ / 4 := by
    rw [Real.sqrt_zero, mul_zero]
    exact div_pos (shockCoeff_pos hg) (by norm_num)
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp (h.eventually (gt_mem_nhds h0))
  refine ⟨min (1/2) (r/2), by positivity, ?_⟩
  intro c hc hcr
  obtain ⟨hu,hv⟩ := le_min_iff.mp hcr
  exact ⟨hu,he (by rw [Real.dist_eq, sub_zero, abs_of_pos hc]; linarith : dist c 0 < r)⟩

/-- The conditional implication in §6.1. The fixed point and the estimates
are explicit inputs; they are not assertions of existence of trial paths. -/
theorem match_of_errors {a : Strengths n} {star out : CellMeans n}
    {pulses : Fin j → Strengths n} {c C D V : ℝ}
    (hg : 1 < γ) (hj : 0 < j) (hb : 0 < b) (hbc : b ≤ c) (hc : c ≤ 1/2)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hsmall : C * (3+D) * √c < shockCoeff γ / 4)
    (hV : V ≤ D * j * b^3)
    (hp : ∀ i, ‖pulses i - deriv (jump γ) b • a‖ ≤ C * c * b^3)
    (hrest : ‖(adjacent out - adjacent star) - ∑ i, pulses i‖ ≤
      C * (c*j*b^3 + b^6 + b^2*V))
    (hfix : a = radial (√c*b) (beforeProjection γ b j a star out)) :
    adjacent star = adjacent out ∧ (∃ z : ℝ, ∀ i, star i = out i + z) :=
  match_fixed hg hj hb hfix
    (preprojection_lt hg hj hb hbc hc hC hD hsmall hV hp hrest)

end Glass

