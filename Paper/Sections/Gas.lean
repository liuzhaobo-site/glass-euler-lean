import Paper.Basic.Shock
import Paper.Defs.Euler

noncomputable section
open Real
namespace Glass

variable {γ b τ τ' P P' v v' s : ℝ}

/-- Componentwise Rankine–Hugoniot relation in the variables on p. 2. -/
def RH (γ s τ v P τ' v' P' : ℝ) : Prop :=
  s * (τ' - τ) = -(v' - v) ∧ s * (v' - v) = P' - P ∧
  s * ((P' * τ' / (γ - 1) + v' ^ 2 / 2) - (P * τ / (γ - 1) + v ^ 2 / 2)) =
    P' * v' - P * v

theorem energy_jump (hs : s ≠ 0) (hr : RH γ s τ v P τ' v' P') :
    (P' * τ' - P * τ) / (γ-1) + (P' + P) * (τ'-τ) / 2 = 0 := by
  obtain ⟨hm,hp,he⟩ := hr
  apply mul_left_cancel₀ hs
  rw [sub_div]
  linear_combination he + (P' + P)/2 * hm - (v' + v)/2 * hp

private theorem volume_aux (hg : 1 < γ) (hp : 0 < P)
    (h : (P * exp b * τ' - P * τ) / (γ-1) + (P * exp b + P) * (τ'-τ) / 2 = 0) :
    τ' * chi γ b ^ 2 = τ * exp b * chi γ (-b) ^ 2 := by
  have hγ : 0 < γ := by linarith
  have hn : 0 < γ - 1 := by linarith
  rw [chi_sq hg, chi_sq hg, exp_neg]
  unfold alpha
  field_simp at h ⊢
  apply mul_left_cancel₀ hp.ne'
  linear_combination h

private theorem speed_aux (hg : 1 < γ)
    (hm : s * (τ' - τ) = -(v' - v)) (hv : s * (v' - v) = P * exp b - P)
    (hb : b ≠ 0) (ht : τ' * chi γ b ^ 2 = τ * exp b * chi γ (-b) ^ 2) :
    s^2 * τ = γ * P * chi γ b ^ 2 := by
  have hγ : 0 < γ := by linarith
  have hd : γ * (chi γ b ^ 2 - exp b * chi γ (-b) ^ 2) = exp b - 1 := by
    rw [chi_sq hg, chi_sq hg, exp_neg]
    unfold alpha
    field_simp
    ring
  have hv' : s^2 * (τ - τ') = P * (exp b - 1) := by
    linear_combination hv - s * hm
  have hc : exp b - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hb (Real.exp_injective (h.trans Real.exp_zero.symm)))
  apply mul_right_cancel₀ hc
  linear_combination γ * chi γ b ^ 2 * hv' + γ * s^2 * ht - s^2 * τ * hd

theorem entropy_jump_formula (hg : 1 < γ) (hp : 0 < P) (ht : 0 < τ) (ht' : 0 < τ')
    (hv : τ' * chi γ b ^ 2 = τ * exp b * chi γ (-b) ^ 2) :
    log (P * exp b * τ' ^ γ) = log (P * τ ^ γ) + jump γ b := by
  have hx := chi_pos hg b
  have hy := chi_pos hg (-b)
  have he := congrArg log hv
  rw [log_mul ht'.ne' (by positivity), log_mul (by positivity) (by positivity),
    log_mul ht.ne' (exp_pos _).ne', log_exp, log_pow, log_pow] at he
  norm_num at he
  rw [log_mul (by positivity) (by positivity), log_mul hp.ne' (exp_pos _).ne',
    log_exp, log_mul hp.ne' (by positivity), log_rpow ht', log_rpow ht,
    jump, log_div hy.ne' hx.ne']
  linear_combination γ * he

/-- (3.3). Take ε = sign s. Both orientations and either sign of b are covered. -/
theorem shockRelations (hg : 1 < γ) (hp : 0 < P) (ht : 0 < τ) (ht' : 0 < τ')
    (hs : s ≠ 0) (hb : b ≠ 0) (hq : P' = P * exp b)
    (hr : RH γ s τ v P τ' v' P') :
    τ' / τ = exp b * chi γ (-b)^2 / chi γ b^2 ∧
    |s| = √(γ * P / τ) * chi γ b ∧ |s| = √(γ * P' / τ') * chi γ (-b) ∧
    log P' = log P + b ∧ v' = v + (P'-P)/s ∧
    entropyW γ (triple τ' v' P') = entropyW γ (triple τ v P) + jump γ b := by
  subst P'
  have hγ : 0 < γ := by linarith
  have hv := volume_aux hg hp (energy_jump hs hr)
  have hx := chi_pos hg b
  have hy := chi_pos hg (-b)
  have ha := speed_aux hg hr.1 hr.2.1 hb hv
  have ha' : s^2 * τ' = γ * (P * exp b) * chi γ (-b)^2 := by
    apply mul_right_cancel₀ (pow_pos hx 2).ne'
    linear_combination s^2 * hv + exp b * chi γ (-b)^2 * ha
  refine ⟨?_, ?_, ?_, ?_, ?_, entropy_jump_formula hg hp ht ht' hv⟩
  · rw [div_eq_div_iff ht.ne' (by positivity)]
    exact hv.trans (by ring)
  · apply (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div]
    exact (eq_div_iff ht.ne').mpr ha
  · apply (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div]
    exact (eq_div_iff ht'.ne').mpr ha'
  · rw [log_mul hp.ne' (exp_pos _).ne', log_exp]
  · rw [← sub_eq_iff_eq_add', eq_div_iff hs, mul_comm]
    exact hr.2.1

theorem rh_swap (hr : RH γ s τ v P τ' v' P') (hq : P' = P * exp b) :
    RH γ s τ' v' P' τ v P ∧ P = P' * exp (-b) := by
  obtain ⟨hm,hp,he⟩ := hr
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · linear_combination -hm
  · linear_combination -hp
  · linear_combination -he
  · rw [hq, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

theorem rh_of_euler (hg : 1 < γ) (ht : 0 < τ) (ht' : 0 < τ')
    (h : let u := conserved γ (triple τ v P)
         let u' := conserved γ (triple τ' v' P')
         s • (u' - u) = flux γ u' - flux γ u) :
    RH γ s τ v P τ' v' P' := by
  dsimp only [flux] at h
  rw [pressure_conserved hg (w := triple τ' v' P') ht',
      pressure_conserved hg (w := triple τ v P) ht] at h
  have hm := congrArg (fun x : State => x 0) h
  have hv := congrArg (fun x : State => x 1) h
  have he := congrArg (fun x : State => x 2) h
  refine ⟨?_,hv,he⟩
  change s * (τ' - τ) = -v' - -v at hm
  rw [hm]
  ring

theorem signed_shock {ε : ℝ} (hg : 1 < γ) (hp : 0 < P) (ht : 0 < τ) (ht' : 0 < τ')
    (hs : s ≠ 0) (hb : b ≠ 0) (hq : P' = P * exp b)
    (hr : RH γ s τ v P τ' v' P') (hd : (ε = 1 ∧ 0 < s) ∨ (ε = -1 ∧ s < 0)) :
    s = ε * √(γ * P / τ) * chi γ b ∧ s = ε * √(γ * P' / τ') * chi γ (-b) ∧
    ε * (if 0 < s then log P - log P' else log P' - log P) = -b := by
  obtain ⟨_,ha,ha',hl,_,_⟩ := shockRelations hg hp ht ht' hs hb hq hr
  rw [mul_assoc, mul_assoc ε, ← ha, ← ha', hl]
  rcases hd with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · simp [h, abs_of_pos h]
  · simp [not_lt.mpr h.le, abs_of_neg h]

theorem shock_entropy_bounds (hg : 1 < γ) (hp : 0 < P) (ht : 0 < τ) (ht' : 0 < τ')
    (hs : s ≠ 0) (hb : 0 < b) (hb' : b ≤ 1/2) (hq : P' = P * exp b)
    (hr : RH γ s τ v P τ' v' P') :
    let ΔS := entropyW γ (triple τ' v' P') - entropyW γ (triple τ v P)
    0 < ΔS ∧ shockCoeff γ / 12 * b^3 ≤ ΔS ∧
      ΔS ≤ (2 * shockCoeff γ / 3) * b^3 := by
  obtain ⟨_,_,_,_,_,he⟩ := shockRelations hg hp ht ht' hs hb.ne' hq hr
  dsimp only
  rw [he, add_sub_cancel_left]
  have hc := shockCoeff_pos hg
  exact ⟨lt_of_lt_of_le (by positivity) (jump_bounds hg hb hb').1, jump_bounds hg hb hb'⟩

end Glass
