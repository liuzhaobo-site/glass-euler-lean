import Paper.Sections.Hugoniot

/-!
§3, equations (3.5)–(3.7), for arbitrary conserved states.
Neither the pressure increment nor the orientation of s is prescribed.
-/
open Real
namespace Glass.New12

variable {γ s : ℝ} {u v : State}

/-- Convert the vector identity to all three primitive jump equations. -/
theorem rh_primitive (hg : 1 < γ) (hu : Physical γ u) (hv : Physical γ v)
    (h : s • (v-u) = flux γ v - flux γ u) :
    RH γ s (u 0) (u 1) (pressure γ u) (v 0) (v 1) (pressure γ v) := by
  apply rh_of_euler hg hu.1 hv.1
  change s • (conserved γ (primitive γ v) - conserved γ (primitive γ u)) =
    flux γ (conserved γ (primitive γ v)) - flux γ (conserved γ (primitive γ u))
  rwa [conserved_primitive hg hv,conserved_primitive hg hu]

/-- A nonstationary jump between distinct states necessarily changes the
pressure. For zero speed this conclusion would fail for contacts. -/
theorem rh_pressure_ne (hne : u ≠ v) (hs : s ≠ 0)
    (h : s • (v-u) = flux γ v - flux γ u) : pressure γ v ≠ pressure γ u := by
  intro hp
  have hv := congrArg (fun z : State => z 1) h
  change s * (v 1 - u 1) = pressure γ v - pressure γ u at hv
  rw [hp,sub_self] at hv
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left hs)
  have hf : flux γ v = flux γ u := by rw [flux,flux,hp,he]
  rw [hf,sub_self] at h
  exact hne (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left hs)).symm

/-- In particular the logarithmic jump b is not an independent hypothesis. -/
theorem rh_jump {γ : ℝ} {u v : State} {s : ℝ} (hg : 1 < γ)
    (hu : Physical γ u) (hv : Physical γ v) (hne : u ≠ v) (hs : s ≠ 0)
    (h : s • (v-u) = flux γ v - flux γ u) :
    let b := Real.log (pressure γ v) - Real.log (pressure γ u)
    b ≠ 0 ∧ |s| = shockSpeed γ u b ∧ entropy γ v - entropy γ u = jump γ b := by
  intro b
  have hq : pressure γ v = pressure γ u * exp b := by
    rw [show b = log (pressure γ v) - log (pressure γ u) from rfl,exp_sub,
      exp_log hv.2,exp_log hu.2,mul_div_cancel₀ _ hu.2.ne']
  have hb : b ≠ 0 := by
    intro hz
    rw [hz,exp_zero,mul_one] at hq
    exact rh_pressure_ne hne hs h hq
  obtain ⟨_,ha,_,_,_,he⟩ := shockRelations hg hu.2 hu.1 hv.1 hs hb hq
    (rh_primitive hg hu hv h)
  exact ⟨hb,ha,sub_eq_iff_eq_add'.mpr he⟩

/-- Both volume relations in (3.5), retaining the pressure jump and
the velocity formula for either sign of the propagation speed. -/
theorem rh_35 (hg : 1 < γ) (hu : Physical γ u) (hv : Physical γ v)
    (hne : u ≠ v) (hs : s ≠ 0) (h : s • (v-u) = flux γ v - flux γ u) :
    s^2 * (u 0 - v 0) = pressure γ v - pressure γ u ∧
    (pressure γ v * v 0 - pressure γ u * u 0) / (γ-1) =
      (pressure γ v + pressure γ u) / 2 * (u 0 - v 0) ∧
    s^2 * v 0 / γ = (1-alpha γ) * pressure γ u + alpha γ * pressure γ v ∧
    s^2 * u 0 / γ = alpha γ * pressure γ u + (1-alpha γ) * pressure γ v ∧
    v 1 = u 1 + (pressure γ v - pressure γ u) / s := by
  have hr := rh_primitive hg hu hv h
  have hγ := zero_lt_one.trans hg
  have hτ := hu.1
  have hp := hu.2
  have hd : s^2 * (u 0 - v 0) = pressure γ v - pressure γ u := by
    linear_combination hr.2.1 - s * hr.1
  have hs₀ : s^2 * u 0 / γ = alpha γ * pressure γ u + (1-alpha γ) * pressure γ v := by
    have he := (rh_jump hg hu hv hne hs h).2.1
    rw [← sq_abs s,he,shockSpeed,mul_pow,sq_sqrt (by positivity),chi_sq hg,
      exp_sub,exp_log hv.2,exp_log hu.2]
    field_simp
  refine ⟨hd,?_,?_,hs₀,?_⟩
  · linear_combination energy_jump hs hr
  · have hz := (div_eq_iff hγ.ne').mp hs₀
    apply (div_eq_iff hγ.ne').mpr
    unfold alpha at hz ⊢
    field_simp at hz ⊢
    linarith only [hd,hz]
  · rw [← sub_eq_iff_eq_add',eq_div_iff hs,mul_comm]
    exact hr.2.1

end Glass.New12
#print axioms Glass.New12.rh_jump
#print axioms Glass.New12.rh_35
