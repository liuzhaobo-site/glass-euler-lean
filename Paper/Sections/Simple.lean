import Paper.Sections.Exponent

/-! Gas coordinates and acoustic integral curves, §3, (3.1). -/
noncomputable section
open Real
namespace Glass
variable {γ ε : ℝ}

def beta (γ : ℝ) := 1 / (2 * γ)
def gasTau (γ q S : ℝ) := exp ((S-q)/γ)
def gasH (γ q S : ℝ) := exp (alpha γ * q + beta γ * S)
def acousticC (γ q S : ℝ) := cOut γ 0 S q
def zInvariant (γ η q v S : ℝ) := v + η * (exp q / (alpha γ * acousticC γ q S))

theorem gasTau_entropy (hγ : 1 < γ) (q S : ℝ) :
    log (exp q * gasTau γ q S ^ γ) = S := by
  have hg : 0 < γ := by linarith
  unfold gasTau
  rw [log_mul (exp_pos _).ne' (rpow_pos_of_pos (exp_pos _) _).ne', log_rpow (exp_pos _),
    log_exp, log_exp]
  field_simp
  ring

theorem gasTau_of_physical (hγ : 1 < γ) {P τ : ℝ} (hp : 0 < P) (ht : 0 < τ) :
    gasTau γ (log P) (log (P * τ^γ)) = τ := by
  have hg : 0 < γ := by linarith
  rw [gasTau, log_mul hp.ne' (rpow_pos_of_pos ht _).ne', log_rpow ht,
    add_sub_cancel_left, mul_div_cancel_left₀ _ hg.ne', exp_log ht]

theorem gasH_eq (hγ : 1 < γ) (q S : ℝ) :
    gasH γ q S = √(exp q * gasTau γ q S) := by
  have hg : 0 < γ := by linarith
  rw [gasH, gasTau, ← exp_add, ← exp_half]
  congr 1
  unfold alpha beta
  field_simp
  ring

theorem acousticC_eq (hγ : 1 < γ) (q S : ℝ) :
    acousticC γ q S = √(γ * exp q / gasTau γ q S) := by
  rw [acousticC, cOut_eq hγ, zero_add, sub_zero, gasTau]

theorem acousticC_pos (hγ : 1 < γ) (q S : ℝ) : 0 < acousticC γ q S :=
  cOut_pos hγ 0 S q

theorem gasH_mul_c (γ q S : ℝ) : gasH γ q S * acousticC γ q S = √γ * exp q := by
  rw [gasH, acousticC, cOut, mul_left_comm, ← exp_add]
  unfold beta
  ring_nf

theorem pressure_div_c (hγ : 1 < γ) (q S : ℝ) :
    exp q / acousticC γ q S = gasH γ q S / √γ := by
  have hg : 0 < γ := by linarith
  rw [div_eq_div_iff (acousticC_pos hγ _ _).ne' (Real.sqrt_pos.2 hg).ne', gasH_mul_c,
    mul_comm]

theorem gasH_deriv (γ q S : ℝ) :
    HasDerivAt (fun x => gasH γ x S) (alpha γ * gasH γ q S) q := by
  have h := (((hasDerivAt_id' q).const_mul (alpha γ)).add_const (beta γ*S)).exp
  simp only [mul_one] at h
  rw [mul_comm]
  exact h

theorem acousticC_deriv (γ q S : ℝ) :
    HasDerivAt (fun x => acousticC γ x S) ((1-alpha γ) * acousticC γ q S) q :=
  cOut_deriv γ 0 S q

private theorem z_offset_eq (hγ : 1 < γ) (q S : ℝ) :
    exp q / (alpha γ * acousticC γ q S) = gasH γ q S / (√γ * alpha γ) := by
  rw [mul_comm (alpha γ), ← div_div, pressure_div_c hγ, div_div]

theorem zInvariant_deriv (hγ : 1 < γ) {q v : ℝ → ℝ} {q' v' t : ℝ}
    (hq : HasDerivAt q q' t) (hv : HasDerivAt v v' t) (η S : ℝ) :
    HasDerivAt (fun x => zInvariant γ η (q x) (v x) S)
      (v' + η * (deriv (fun x => exp (q x)) t / acousticC γ (q t) S)) t := by
  have ha := (alpha_bounds hγ).1
  have heq : (fun x => zInvariant γ η (q x) (v x) S) =
      fun x => v x + η * (gasH γ (q x) S / (√γ * alpha γ)) := by
    funext x
    rw [zInvariant, z_offset_eq hγ]
  rw [heq, hq.exp.deriv]
  have hd := ((gasH_deriv γ (q t) S).comp t hq).div_const (√γ * alpha γ)
  convert hv.add (hd.const_mul η) using 1
  · rfl
  rw [mul_div_right_comm, pressure_div_c hγ]
  field_simp

def simpleQ (ε q₀ σ : ℝ) := q₀ + ε*σ
def simpleV (γ ε q₀ v₀ S σ : ℝ) :=
  v₀ + ε * ((gasH γ (simpleQ ε q₀ σ) S - gasH γ q₀ S)/(√γ * alpha γ))

@[simp] theorem simpleQ_zero (ε q₀ : ℝ) : simpleQ ε q₀ 0 = q₀ := by simp [simpleQ]
@[simp] theorem simpleV_zero (γ ε q₀ v₀ S : ℝ) : simpleV γ ε q₀ v₀ S 0 = v₀ := by simp [simpleV]

theorem simpleQ_deriv (ε q₀ σ : ℝ) : HasDerivAt (simpleQ ε q₀) ε σ :=
  (hasDerivAt_const_mul ε).const_add q₀

theorem simpleV_deriv (hγ : 1 < γ) (hε : ε^2 = 1) (q₀ v₀ S σ : ℝ) :
    HasDerivAt (simpleV γ ε q₀ v₀ S) (gasH γ (simpleQ ε q₀ σ) S / √γ) σ := by
  have ha := (alpha_bounds hγ).1
  have hd := (gasH_deriv γ (simpleQ ε q₀ σ) S).comp σ (simpleQ_deriv ε q₀ σ)
  convert (((hd.sub_const (gasH γ q₀ S)).div_const (√γ * alpha γ)).const_mul ε).const_add v₀
      using 1
  · rfl
  field_simp
  simp [hε]

theorem simple_speed_deriv (γ : ℝ) (hε : ε^2 = 1) (q₀ S σ : ℝ) :
    HasDerivAt (fun x => ε * acousticC γ (simpleQ ε q₀ x) S)
      ((1-alpha γ) * acousticC γ (simpleQ ε q₀ σ) S) σ := by
  have hd := (acousticC_deriv γ (simpleQ ε q₀ σ) S).comp σ (simpleQ_deriv ε q₀ σ)
  convert hd.const_mul ε using 1
  · rfl
  linear_combination -(1-alpha γ)*acousticC γ (simpleQ ε q₀ σ) S*hε

theorem simple_invariant (hγ : 1 < γ) (ε q₀ v₀ S σ : ℝ) :
    zInvariant γ (-ε) (simpleQ ε q₀ σ) (simpleV γ ε q₀ v₀ S σ) S =
    zInvariant γ (-ε) q₀ v₀ S := by
  rw [zInvariant, zInvariant, simpleV, z_offset_eq hγ, z_offset_eq hγ]
  ring

theorem simple_wave (hγ : 1 < γ) (hε : ε^2 = 1) (q₀ v₀ S σ : ℝ) :
    HasDerivAt (fun _ : ℝ => S) 0 σ ∧
    HasDerivAt (simpleQ ε q₀) ε σ ∧
    HasDerivAt (simpleV γ ε q₀ v₀ S) (gasH γ (simpleQ ε q₀ σ) S / √γ) σ ∧
    HasDerivAt (fun x => ε * acousticC γ (simpleQ ε q₀ x) S)
      ((1-alpha γ) * acousticC γ (simpleQ ε q₀ σ) S) σ ∧
    zInvariant γ (-ε) (simpleQ ε q₀ σ) (simpleV γ ε q₀ v₀ S σ) S =
      zInvariant γ (-ε) q₀ v₀ S :=
  ⟨hasDerivAt_const _ _, simpleQ_deriv _ _ _, simpleV_deriv hγ hε _ _ _ _,
    simple_speed_deriv γ hε _ _ _, simple_invariant hγ _ _ _ _ _⟩

end Glass
