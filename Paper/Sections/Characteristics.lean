import Paper.Sections.Simple
import Paper.Defs.Euler
import Paper.Sections.EntropyPair
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The flux Jacobian and characteristic curves in conserved variables, §3. -/
noncomputable section
open Real
namespace Glass
variable {γ ε : ℝ}

def gasState (γ q v S : ℝ) : State :=
  conserved γ (triple (gasTau γ q S) v (exp q))

def gasTangent (γ q v S dq dv dS : ℝ) : State :=
  let dτ := gasTau γ q S * ((dS-dq)/γ)
  triple dτ dv ((exp q*dq*gasTau γ q S + exp q*dτ)/(γ-1) + v*dv)

theorem gasState_pressure (hγ : 1 < γ) (q v S : ℝ) :
    pressure γ (gasState γ q v S) = exp q := pressure_conserved hγ (exp_pos _)

theorem gasState_physical (hγ : 1 < γ) (q v S : ℝ) : Physical γ (gasState γ q v S) :=
  ⟨exp_pos _, by rw [gasState_pressure hγ]; exact exp_pos _⟩

theorem gasState_entropy (hγ : 1 < γ) (q v S : ℝ) :
    entropy γ (gasState γ q v S) = S := by
  rw [gasState, entropy_conserved hγ (exp_pos _)]
  exact gasTau_entropy hγ q S

theorem gasState_flux (hγ : 1 < γ) (q v S : ℝ) :
    flux γ (gasState γ q v S) = triple (-v) (exp q) (exp q * v) := by
  rw [flux, gasState_pressure hγ]
  rfl

theorem gasState_surj (hγ : 1 < γ) {u : State} (hu : Physical γ u) :
    gasState γ (log (pressure γ u)) (u 1) (entropy γ u) = u := by
  have ht := hu.1
  have hn : 0 < γ-1 := by linarith
  change conserved γ (triple (gasTau γ (log (pressure γ u)) (log (pressure γ u * u 0 ^ γ)))
    (u 1) (exp (log (pressure γ u)))) = _
  rw [gasTau_of_physical hγ hu.2 ht, exp_log hu.2]
  ext i
  fin_cases i
  · rfl
  · rfl
  change pressure γ u * u 0 / (γ-1) + u 1^2/2 = u 2
  unfold pressure
  field_simp
  ring

theorem contact_iff (hγ : 1 < γ) (q v S q' v' S' : ℝ) :
    flux γ (gasState γ q v S) = flux γ (gasState γ q' v' S') ↔ q = q' ∧ v = v' := by
  rw [gasState_flux hγ, gasState_flux hγ]
  constructor
  · intro h
    exact ⟨exp_injective (congrArg (fun w : State => w 1) h),
      neg_injective (congrArg (fun w : State => w 0) h)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem triple_deriv {x y z : ℝ → ℝ} {a b c t : ℝ}
    (hx : HasDerivAt x a t) (hy : HasDerivAt y b t) (hz : HasDerivAt z c t) :
    HasDerivAt (fun s => triple (x s) (y s) (z s)) (triple a b c) t := by
  have hp : HasDerivAt (fun s => ![x s, y s, z s]) ![a,b,c] t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt t hp

theorem gasState_deriv {q v S : ℝ → ℝ} {a b c t : ℝ}
    (hq : HasDerivAt q a t) (hv : HasDerivAt v b t) (hS : HasDerivAt S c t) (γ : ℝ) :
    HasDerivAt (fun x => gasState γ (q x) (v x) (S x))
      (gasTangent γ (q t) (v t) (S t) a b c) t := by
  have ht := ((hS.sub hq).div_const γ).exp
  have hk : HasDerivAt (fun x => v x ^ 2 / 2) (v t * b) t := by
    simpa [mul_assoc] using (hv.fun_pow 2).div_const 2
  exact triple_deriv ht hv (((hq.exp.mul ht).div_const (γ-1)).add hk)

theorem flux_curve_deriv (hγ : 1 < γ) {q v : ℝ → ℝ} {a b t : ℝ}
    (hq : HasDerivAt q a t) (hv : HasDerivAt v b t) (S : ℝ → ℝ) :
    HasDerivAt (fun x => flux γ (gasState γ (q x) (v x) (S x)))
      (triple (-b) (exp (q t)*a) (exp (q t)*a*v t + exp (q t)*b)) t := by
  simp only [gasState_flux hγ]
  exact triple_deriv hv.neg hq.exp (hq.exp.mul hv)

private theorem tangent_identity {P τ c : ℝ} (hγ : 1 < γ) (hε : ε^2 = 1) (hc : 0 < c)
    (h : c^2*τ = γ*P) (v : ℝ) :
    triple (-(P/c)) (P*ε) (P*ε*v + P*(P/c)) =
    (ε*c) • triple (τ*((0-ε)/γ)) (P/c)
      ((P*ε*τ + P*(τ*((0-ε)/γ)))/(γ-1) + v*(P/c)) := by
  have hg : 0 < γ := by linarith
  have hn : 0 < γ-1 := by linarith
  ext i
  fin_cases i
  · change -(P/c) = (ε*c) * (τ*((0-ε)/γ))
    field_simp
    linear_combination c^2*τ*hε + h
  · change P*ε = (ε*c)*(P/c)
    field_simp
  · change P*ε*v + P*(P/c) =
      (ε*c) * ((P*ε*τ + P*(τ*((0-ε)/γ)))/(γ-1) + v*(P/c))
    have he : (P*ε*τ + P*(τ*((0-ε)/γ)))/(γ-1) = P*ε*τ/γ := by
      field_simp
      ring
    rw [he]
    field_simp
    linear_combination -P*c^2*τ*hε - P*h

theorem simple_state_deriv (hγ : 1 < γ) (hε : ε^2 = 1) (q v S : ℝ) :
    HasDerivAt (fun σ => gasState γ (simpleQ ε q σ) (simpleV γ ε q v S σ) S)
      (gasTangent γ q v S ε (exp q/acousticC γ q S) 0) 0 := by
  have hd := gasState_deriv (simpleQ_deriv ε q 0) (simpleV_deriv hγ hε q v S 0)
    (hasDerivAt_const (0 : ℝ) S) γ
  simpa only [simpleQ_zero, simpleV_zero, pressure_div_c hγ] using hd

theorem contact_state_deriv (γ q v S : ℝ) :
    HasDerivAt (fun σ => gasState γ q v (S+σ)) (gasTangent γ q v S 0 0 1) 0 := by
  have hd := gasState_deriv (hasDerivAt_const (0 : ℝ) q) (hasDerivAt_const (0 : ℝ) v)
    ((hasDerivAt_id' (0 : ℝ)).const_add S) γ
  simpa only [add_zero] using hd

set_option maxHeartbeats 600000 in
theorem flux_tangent (hγ : 1 < γ) (q v S a b d : ℝ) :
    fderiv ℝ (flux γ) (gasState γ q v S) (gasTangent γ q v S a b d) =
      triple (-b) (exp q*a) (exp q*a*v + exp q*b) := by
  have h (r k : ℝ) : HasDerivAt (fun t : ℝ => r+k*t) k 0 :=
    (hasDerivAt_const_mul k).const_add r
  have hu := gasState_deriv (h q a) (h v b) (h S d) γ
  have hf := flux_curve_deriv hγ (h q a) (h v b) (fun t => S+d*t)
  simp only [mul_zero, add_zero] at hu hf
  have hd := (flux_diff (gasState_physical hγ q v S)).hasFDerivAt
  exact (hd.comp_hasDerivAt_of_eq 0 hu (by simp)).unique hf

theorem acoustic_eigen (hγ : 1 < γ) (hε : ε^2 = 1) (q v S : ℝ) :
    let w := gasTangent γ q v S ε (exp q/acousticC γ q S) 0
    w ≠ 0 ∧ fderiv ℝ (flux γ) (gasState γ q v S) w = (ε*acousticC γ q S) • w := by
  have hc := acousticC_pos hγ q S
  have h : acousticC γ q S ^ 2 * gasTau γ q S = γ * exp q := by
    have ht : 0 < gasTau γ q S := exp_pos _
    have hg : 0 < γ := by linarith
    rw [acousticC_eq hγ, sq_sqrt (by positivity), div_mul_cancel₀ _ ht.ne']
  constructor
  · exact fun he => (div_pos (exp_pos q) hc).ne' (congrArg (fun w : State => w 1) he)
  · rw [flux_tangent hγ]
    exact tangent_identity hγ hε hc h v

theorem contact_eigen (hγ : 1 < γ) (q v S : ℝ) :
    let w := gasTangent γ q v S 0 0 1
    w ≠ 0 ∧ fderiv ℝ (flux γ) (gasState γ q v S) w = 0 := by
  have hg : 0 < γ := by linarith
  have ht : 0 < gasTau γ q S := exp_pos _
  constructor
  · have hp : 0 < gasTau γ q S * ((1-0)/γ) := by rw [sub_zero]; positivity
    exact fun he => hp.ne' (congrArg (fun w : State => w 0) he)
  · rw [flux_tangent hγ]
    simp only [neg_zero, mul_zero, zero_mul, add_zero]
    ext i
    fin_cases i <;> rfl


private theorem tangent_surj (hγ : 1 < γ) (q v S : ℝ) (w : State) :
    ∃ a d : ℝ, gasTangent γ q v S a (w 1) d = w := by
  have hg : 0 < γ := by linarith
  have ht : 0 < gasTau γ q S := exp_pos _
  have hn : 0 < γ-1 := by linarith
  let a := ((γ-1)*(w 2-v*w 1)-exp q*w 0)/(exp q*gasTau γ q S)
  let d := a + γ*w 0/gasTau γ q S
  have h0 : gasTau γ q S * ((d-a)/γ) = w 0 := by
    unfold d
    rw [add_sub_cancel_left]
    field_simp
  refine ⟨a,d,?_⟩
  unfold gasTangent
  dsimp only
  rw [h0]
  ext i
  fin_cases i
  · rfl
  · rfl
  change (exp q*a*gasTau γ q S + exp q*w 0)/(γ-1) + v*w 1 = w 2
  unfold a
  field_simp
  ring

set_option maxHeartbeats 600000 in
private theorem eigen_necessary (hγ : 1 < γ) (q v S : ℝ) {w : State} {s : ℝ}
    (hw : w ≠ 0) (he : fderiv ℝ (flux γ) (gasState γ q v S) w = s • w) :
    s = -acousticC γ q S ∨ s = 0 ∨ s = acousticC γ q S := by
  by_cases hs : s = 0
  · exact Or.inr (Or.inl hs)
  obtain ⟨a,d,ht⟩ := tangent_surj hγ q v S w
  have hf := flux_tangent hγ q v S a (w 1) d
  rw [ht, he] at hf
  have hm : -(w 1) = s*w 0 := congrArg (fun x : State => x 0) hf.symm
  have hp : exp q*a = s*w 1 := congrArg (fun x : State => x 1) hf.symm
  have hg : exp q*a*v+exp q*w 1 = s*w 2 := congrArg (fun x : State => x 2) hf.symm
  have hk : w 2 = v*w 1-exp q*w 0 := by
    apply mul_left_cancel₀ hs
    linear_combination -hg + v*hp - exp q*hm
  have hx : w 0 ≠ 0 := by
    intro h0
    have h1 : w 1 = 0 := by simpa [h0] using hm
    have h2 : w 2 = 0 := by simp [hk, h1, h0]
    apply hw
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hvol : gasTau γ q S * ((d-a)/γ) = w 0 := congrArg (fun x : State => x 0) ht
  have he₂ : (exp q*a*gasTau γ q S+exp q*(gasTau γ q S*((d-a)/γ)))/(γ-1)+v*w 1 = w 2 :=
    congrArg (fun x : State => x 2) ht
  rw [hvol, hk, ← eq_sub_iff_add_eq, div_eq_iff (sub_pos.mpr hγ).ne'] at he₂
  have hτ : 0 < gasTau γ q S := exp_pos _
  have hc : s^2 = acousticC γ q S ^ 2 := by
    have hgp : 0 < γ := by linarith
    rw [acousticC_eq hγ, sq_sqrt (by positivity), eq_div_iff hτ.ne']
    apply mul_right_cancel₀ hx
    linear_combination -he₂ + gasTau γ q S*hp - s*gasTau γ q S*hm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h

/-- Complete list of Lagrangian characteristic speeds on the physical domain. -/
theorem characteristic_speeds (hγ : 1 < γ) {u : State} (hu : Physical γ u) (s : ℝ) :
    (∃ w : State, w ≠ 0 ∧ fderiv ℝ (flux γ) u w = s • w) ↔
      s = -√(γ * pressure γ u / u 0) ∨ s = 0 ∨ s = √(γ * pressure γ u / u 0) := by
  let q := log (pressure γ u)
  let S := entropy γ u
  have hu' : gasState γ q (u 1) S = u := gasState_surj hγ hu
  have hτ : gasTau γ q S = u 0 := congrArg (fun x : State => x 0) hu'
  have hc : acousticC γ q S = √(γ * pressure γ u / u 0) := by
    rw [acousticC_eq hγ, hτ, show exp q = pressure γ u from exp_log hu.2]
  rw [← hc]
  constructor
  · rintro ⟨w,hw,he⟩
    exact eigen_necessary hγ q (u 1) S hw (by rw [hu']; exact he)
  · intro h
    have hleft : ∀ s : ℝ, (∃ w : State, w ≠ 0 ∧ fderiv ℝ (flux γ) (gasState γ q (u 1) S) w = s • w) → (∃ w : State, w ≠ 0 ∧ fderiv ℝ (flux γ) u w = s • w) := by
      intro s h
      rwa [hu'] at h
    apply hleft
    rcases h with rfl | rfl | rfl
    · have hh := acoustic_eigen hγ (ε := -1) (by norm_num) q (u 1) S
      exact ⟨_, hh.1, by simpa only [neg_one_mul] using hh.2⟩
    · have hh := contact_eigen hγ q (u 1) S
      exact ⟨_, hh.1, by rw [zero_smul]; exact hh.2⟩
    · have hh := acoustic_eigen hγ (ε := 1) (by norm_num) q (u 1) S
      exact ⟨_, hh.1, by simpa only [one_mul] using hh.2⟩

end Glass
