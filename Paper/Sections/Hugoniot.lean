import Paper.Sections.Gas
import Paper.Sections.Charts
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The positive-speed Hugoniot family issued from a physical state.
The parameter is the logarithmic pressure increment. -/
noncomputable section
open Real
open scoped ContDiff
namespace Glass

def shockSpeed (γ : ℝ) (p : State) (b : ℝ) :=
  Real.sqrt (γ * pressure γ p / p 0) * chi γ b

def shockState (γ : ℝ) (p : State) (b : ℝ) :=
  conserved γ (triple (p 0 * Real.exp b * chi γ (-b)^2 / chi γ b^2)
    (p 1 + (pressure γ p * Real.exp b - pressure γ p) / shockSpeed γ p b)
    (pressure γ p * Real.exp b))

variable {γ : ℝ} {p : State}

private theorem sound_pos (hg : 1 < γ) (hp : Physical γ p) :
    0 < Real.sqrt (γ * pressure γ p / p 0) :=
  Real.sqrt_pos.mpr (div_pos (mul_pos (zero_lt_one.trans hg) hp.2) hp.1)

theorem shockSpeed_pos (hg : 1 < γ) (hp : Physical γ p) (b : ℝ) :
    0 < shockSpeed γ p b := mul_pos (sound_pos hg hp) (chi_pos hg b)

theorem shockSpeed_strictMono (hg : 1 < γ) (hp : Physical γ p) :
    StrictMono (shockSpeed γ p) := by
  intro x y h
  apply mul_lt_mul_of_pos_left _ (sound_pos hg hp)
  have ha := (alpha_bounds hg).2
  apply (sq_lt_sq₀ (chi_pos hg x).le (chi_pos hg y).le).mp
  rw [chi_sq hg, chi_sq hg]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (exp_lt_exp.mpr h) (by linarith)) _

private theorem chi_smooth (hg : 1 < γ) : ContDiff ℝ ∞ (chi γ) := by
  have h : ContDiff ℝ ∞ (fun b : ℝ => alpha γ + (1 - alpha γ) * exp b) := by fun_prop
  refine h.sqrt (fun b => ?_)
  rw [← chi_sq hg]
  exact (pow_pos (chi_pos hg b) _).ne'

theorem shockSpeed_smooth (hg : 1 < γ) (p : State) : ContDiff ℝ ∞ (shockSpeed γ p) :=
  (contDiff_const (c := Real.sqrt (γ * pressure γ p / p 0))).mul (chi_smooth hg)

theorem shockSpeed_deriv_pos (hg : 1 < γ) (hp : Physical γ p) (b : ℝ) :
    0 < deriv (shockSpeed γ p) b := by
  have hr : alpha γ + (1-alpha γ) * exp b ≠ 0 := by
    rw [← chi_sq hg]
    exact (pow_pos (chi_pos hg b) _).ne'
  have h := ((((Real.hasDerivAt_exp b).const_mul (1-alpha γ)).const_add (alpha γ)).sqrt
    hr).const_mul (Real.sqrt (γ * pressure γ p / p 0))
  have h' : deriv (shockSpeed γ p) b =
      Real.sqrt (γ * pressure γ p / p 0) * ((1-alpha γ) * exp b / (2 * chi γ b)) :=
    h.deriv
  rw [h']
  have ha := (alpha_bounds hg).2
  exact mul_pos (sound_pos hg hp) (div_pos (mul_pos (by linarith) (exp_pos _))
    (mul_pos (by norm_num) (chi_pos hg _)))

theorem shockState_zero (hg : 1 < γ) (hp : Physical γ p) :
    shockState γ p 0 = p := by
  simpa [shockState,primitive] using conserved_primitive hg hp

private theorem volume_pos (hg : 1 < γ) (hp : Physical γ p) (b : ℝ) :
    0 < p 0 * exp b * chi γ (-b)^2 / chi γ b^2 :=
  div_pos (mul_pos (mul_pos hp.1 (exp_pos _)) (pow_pos (chi_pos hg _) _))
    (pow_pos (chi_pos hg _) _)

theorem shockState_physical (hg : 1 < γ) (hp : Physical γ p) (b : ℝ) :
    Physical γ (shockState γ p b) :=
  physical_conserved hg ⟨volume_pos hg hp b, mul_pos hp.2 (exp_pos b)⟩

theorem shockState_pressure (hg : 1 < γ) (hp : Physical γ p) (b : ℝ) :
    pressure γ (shockState γ p b) = pressure γ p * exp b := by
  unfold shockState
  rw [pressure_conserved hg (volume_pos hg hp b)]
  rfl

theorem shockState_smooth (hg : 1 < γ) (hp : Physical γ p) :
    ContDiff ℝ ∞ (shockState γ p) := by
  let w := fun b : ℝ => triple (p 0 * exp b * chi γ (-b)^2 / chi γ b^2)
    (p 1 + (pressure γ p * exp b - pressure γ p) / shockSpeed γ p b)
    (pressure γ p * exp b)
  change ContDiff ℝ ∞ (conserved γ ∘ w)
  apply (conserved_smooth γ).comp
  apply (contDiff_piLp _).mpr
  have he : ContDiff ℝ ∞ exp := by fun_prop
  have hc : ContDiff ℝ ∞ (fun x : ℝ => chi γ (-x)) :=
    (chi_smooth hg).comp contDiff_id.neg
  have hh := (contDiff_const (c := pressure γ p)).mul he
  intro i
  fin_cases i
  · exact (((contDiff_const (c := p 0)).mul he).mul (hc.pow 2)).div
      ((chi_smooth hg).pow 2) (fun x => (pow_pos (chi_pos hg x) _).ne')
  · exact (contDiff_const (c := p 1)).add ((hh.sub (contDiff_const (c := pressure γ p))).div
      (shockSpeed_smooth hg p) (fun x => (shockSpeed_pos hg hp x).ne'))
  · exact hh

theorem shockState_entropy (hg : 1 < γ) (hp : Physical γ p) (b : ℝ) :
    entropy γ (shockState γ p b) = entropy γ p + jump γ b := by
  unfold shockState
  rw [entropy_conserved hg (volume_pos hg hp b)]
  exact entropy_jump_formula hg hp.2 hp.1 (volume_pos hg hp b)
    (div_mul_cancel₀ _ (pow_pos (chi_pos hg b) 2).ne')

private theorem rh_build {s τ v P τ' v' b : ℝ} (hg : 1 < γ) (ht : 0 < τ) (hs : 0 < s)
    (hsq : s^2 = γ * P / τ * chi γ b^2)
    (hv : τ' = τ * exp b * chi γ (-b)^2 / chi γ b^2)
    (hw : v' = v + (P * exp b - P) / s) :
    RH γ s τ v P τ' v' (P * exp b) := by
  have hγ := zero_lt_one.trans hg
  have hn := sub_pos.mpr hg
  have hca := chi_pos hg b
  have hc := pow_pos hca 2
  have hp : s * (v' - v) = P * exp b - P := by
    rw [hw,add_sub_cancel_left,mul_div_cancel₀ _ hs.ne']
  have hm : s * (τ' - τ) = -(v' - v) := by
    have hd : γ * (chi γ b^2 - exp b * chi γ (-b)^2) = exp b - 1 := by
      rw [chi_sq hg,chi_sq hg, exp_neg]
      unfold alpha
      field_simp
      ring
    apply mul_left_cancel₀ hs.ne'
    rw [← mul_assoc, ← pow_two, hsq, mul_neg, hp, hv]
    calc
      _ = -P * (γ * (chi γ b^2 - exp b * chi γ (-b)^2)) := by field_simp; ring
      _ = _ := by rw [hd]; ring
  have he : (P * exp b * τ' - P * τ) / (γ-1) +
      (P * exp b + P) * (τ'-τ) / 2 = 0 := by
    have h : τ' * chi γ b^2 = τ * exp b * chi γ (-b)^2 := (eq_div_iff hc.ne').mp hv
    rw [chi_sq hg, chi_sq hg, exp_neg] at h
    unfold alpha at h
    field_simp at h ⊢
    linear_combination P * h
  refine ⟨hm,hp,?_⟩
  rw [sub_div] at he
  linear_combination s * he - (P * exp b + P)/2 * hm + (v' + v)/2 * hp

theorem euler_of_rh {s τ v P τ' v' P' : ℝ} (hg : 1 < γ) (ht : 0 < τ) (ht' : 0 < τ')
    (hr : RH γ s τ v P τ' v' P') :
    let u := conserved γ (triple τ v P)
    let u' := conserved γ (triple τ' v' P')
    flux γ u' - flux γ u = s • (u' - u) := by
  dsimp only [flux]
  rw [pressure_conserved hg (w := triple τ' v' P') ht',
    pressure_conserved hg (w := triple τ v P) ht]
  ext i
  fin_cases i
  · change -v' - -v = s * (τ' - τ)
    rw [hr.1]
    ring
  · exact hr.2.1.symm
  · exact hr.2.2.symm

theorem shockState_rh (hg : 1 < γ) (hp : Physical γ p) (b : ℝ) :
    flux γ (shockState γ p b) - flux γ p =
      shockSpeed γ p b • (shockState γ p b - p) := by
  have hsq : shockSpeed γ p b ^ 2 = γ * pressure γ p / p 0 * chi γ b ^ 2 := by
    rw [shockSpeed, mul_pow, Real.sq_sqrt (div_pos (mul_pos (zero_lt_one.trans hg)
      hp.2) hp.1).le]
  have h := rh_build (v := p 1) hg hp.1 (shockSpeed_pos hg hp b) hsq rfl rfl
  have he : flux γ (shockState γ p b) - flux γ (conserved γ (primitive γ p)) =
      shockSpeed γ p b • (shockState γ p b - conserved γ (primitive γ p)) :=
    euler_of_rh hg hp.1 (volume_pos hg hp b) h
  rwa [conserved_primitive hg hp] at he

open Set

/-- Joint regularity in the incident state and logarithmic pressure increment. -/
theorem shock_joint_smooth (hg : 1 < γ) :
    ContDiffOn ℝ ∞ (fun z : State × ℝ => shockSpeed γ z.1 z.2)
      ({p | Physical γ p} ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : State × ℝ => shockState γ z.1 z.2)
      ({p | Physical γ p} ×ˢ univ) := by
  let D : Set (State × ℝ) := {p | Physical γ p} ×ˢ univ
  have hP : ContDiffOn ℝ ∞ (fun z : State × ℝ => pressure γ z.1) D :=
    (pressure_smooth γ).comp contDiff_fst.contDiffOn (fun _ h => h.1)
  have hτ : ContDiffOn ℝ ∞ (fun z : State × ℝ => z.1 0) D :=
    ((EuclideanSpace.proj 0 : State →L[ℝ] ℝ).contDiff.comp contDiff_fst).contDiffOn
  have hv : ContDiffOn ℝ ∞ (fun z : State × ℝ => z.1 1) D :=
    ((EuclideanSpace.proj 1 : State →L[ℝ] ℝ).contDiff.comp contDiff_fst).contDiffOn
  have hc : ContDiffOn ℝ ∞ (fun z : State × ℝ => chi γ z.2) D :=
    ((chi_smooth hg).comp contDiff_snd).contDiffOn
  have hc' : ContDiffOn ℝ ∞ (fun z : State × ℝ => chi γ (-z.2)) D :=
    ((chi_smooth hg).comp contDiff_snd.neg).contDiffOn
  have he : ContDiffOn ℝ ∞ (fun z : State × ℝ => exp z.2) D := by fun_prop
  have hs : ContDiffOn ℝ ∞ (fun z : State × ℝ => shockSpeed γ z.1 z.2) D :=
    ((((contDiffOn_const (c := γ)).mul hP).div hτ (fun _ h => h.1.1.ne')).sqrt
      (fun _ h => (div_pos (mul_pos (zero_lt_one.trans hg) h.1.2) h.1.1).ne')).mul hc
  refine ⟨hs,?_⟩
  let w := fun z : State × ℝ => triple (z.1 0 * exp z.2 * chi γ (-z.2)^2 / chi γ z.2^2)
    (z.1 1 + (pressure γ z.1 * exp z.2 - pressure γ z.1) / shockSpeed γ z.1 z.2)
    (pressure γ z.1 * exp z.2)
  change ContDiffOn ℝ ∞ (conserved γ ∘ w) D
  apply (conserved_smooth γ).comp_contDiffOn
  apply (contDiffOn_piLp _).mpr
  intro i
  fin_cases i
  · exact ((hτ.mul he).mul (hc'.pow 2)).div (hc.pow 2)
      (fun z _ => (pow_pos (chi_pos hg z.2) _).ne')
  · exact hv.add (((hP.mul he).sub hP).div hs (fun z h => (shockSpeed_pos hg h.1 z.2).ne'))
  · exact hP.mul he

theorem shock_uniform {γ : ℝ} (hg : 1 < γ) {K : Set State} (hK : IsCompact K)
    (hk : K ⊆ {p | Physical γ p}) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p ∈ K, ∀ b ∈ Set.Icc (0:ℝ) 1,
      c ≤ shockSpeed γ p b ∧ shockSpeed γ p b ≤ C ∧ ‖shockState γ p b - p‖ ≤ C*b := by
  have hsub : K ×ˢ Icc (0:ℝ) 1 ⊆ {p | Physical γ p} ×ˢ univ := Set.prod_mono hk (subset_univ _)
  have hprod := hK.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))
  obtain ⟨hs,hu⟩ := shock_joint_smooth hg
  have hc := hs.continuousOn.mono hsub
  obtain ⟨A,hA⟩ := hprod.exists_bound_of_continuousOn hc
  obtain ⟨B,hB⟩ := hprod.exists_bound_of_continuousOn
    (hc.inv₀ (fun z h => (shockSpeed_pos hg (hk h.1) z.2).ne'))
  have hcv : Convex ℝ ({p | Physical γ p} ×ˢ (univ : Set ℝ)) :=
    (physical_convex hg).prod convex_univ
  obtain ⟨M,hM⟩ := (((hu.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)).locallyLipschitzOn
    hcv).mono hsub).exists_lipschitzOnWith_of_compact hprod
  refine ⟨(|B| + 1)⁻¹, |A| + M + 1, by positivity, by positivity, ?_⟩
  intro p hp b hb
  have h1 : (p,b) ∈ K ×ˢ Icc (0:ℝ) 1 := ⟨hp,hb⟩
  have h0 : (p,(0:ℝ)) ∈ K ×ˢ Icc (0:ℝ) 1 := ⟨hp,left_mem_Icc.mpr zero_le_one⟩
  have ht := shockSpeed_pos hg (hk hp) b
  refine ⟨?_,?_,?_⟩
  · rw [inv_le_comm₀ (by positivity) ht]
    have h : ‖(shockSpeed γ p b)⁻¹‖ ≤ B := hB _ h1
    rw [Real.norm_of_nonneg (inv_pos.mpr ht).le] at h
    exact h.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  · have h : ‖shockSpeed γ p b‖ ≤ A := hA _ h1
    rw [Real.norm_of_nonneg ht.le] at h
    exact h.trans ((le_abs_self _).trans ((le_add_of_nonneg_right M.coe_nonneg).trans
      (le_add_of_nonneg_right zero_le_one)))
  · have h := hM.norm_sub_le h1 h0
    have hn : ‖(p,b) - (p,(0:ℝ))‖ = b := by
      simp [Prod.norm_def, abs_of_nonneg hb.1, max_eq_right hb.1]
    dsimp only at h
    rw [shockState_zero hg (hk hp), hn] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (abs_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one)) hb.1)

end Glass
