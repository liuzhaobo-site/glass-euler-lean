import Paper.Sections.RelativeFlux
import Mathlib.Analysis.Convex.Continuous

/-! A convex entropy, after removing its linear conserved part, is a
continuous nonincreasing function of physical entropy if it factors through it. -/
noncomputable section
open Real
open scoped ContDiff
namespace Glass

private theorem unit_entropy {γ v e s : ℝ}
    (hp : (γ - 1) * (e - v^2 / 2) = exp s) :
    Physical γ (triple 1 v e) ∧ entropy γ (triple 1 v e) = s := by
  have h : pressure γ (triple 1 v e) = exp s := by
    change (γ - 1) / 1 * (e - v^2 / 2) = _
    rwa [div_one]
  refine ⟨⟨one_pos, h.symm ▸ exp_pos s⟩, ?_⟩
  change log (pressure γ (triple 1 v e) * (1:ℝ)^γ) = s
  rw [h,one_rpow,mul_one,log_exp]

private theorem rest_entropy {γ : ℝ} (hg : 1 < γ) (s : ℝ) :
    Physical γ (triple 1 0 (exp s / (γ - 1))) ∧
      entropy γ (triple 1 0 (exp s / (γ - 1))) = s := by
  apply unit_entropy
  rw [zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero,mul_div_cancel₀ _ (sub_pos.mpr hg).ne']

theorem entropy_order {γ : ℝ} (hg : 1 < γ) (E : State → ℝ)
    (h : ConvexOn ℝ {u | Physical γ u} E) (A B C : ℝ) (g : ℝ → ℝ)
    (he : ∀ u, Physical γ u → E u = A * u 0 + B * u 1 + C * u 2 + g (entropy γ u)) :
    Antitone g := by
  intro a b hab
  let e := exp b / (γ-1)
  let v := √(2 * (exp b - exp a) / (γ-1))
  have hγ := sub_pos.mpr hg
  have hv : v^2 = 2 * (exp b - exp a) / (γ-1) :=
    sq_sqrt (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (exp_le_exp.mpr hab))) hγ.le)
  have hp : (γ - 1) * (e - v^2 / 2) = exp a := by
    rw [hv]
    dsimp [e]
    field_simp
    ring
  obtain ⟨hu,hs⟩ := unit_entropy hp
  obtain ⟨hw,ht⟩ := unit_entropy (γ := γ) (v := -v) (e := e) (s := a) (by rwa [neg_sq])
  have hm : (1/2 : ℝ) • triple 1 v e + (1/2 : ℝ) • triple 1 (-v) e = triple 1 0 e := by
    ext i
    fin_cases i
    · change (1/2 : ℝ) * 1 + 1/2 * 1 = 1
      norm_num
    · change (1/2 : ℝ) * v + 1/2 * (-v) = 0
      ring
    · change (1/2 : ℝ) * e + 1/2 * e = e
      ring
  have hc := h.2 hu hw (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨hr,hb⟩ := rest_entropy hg b
  rw [hm,he _ hr,he _ hu,he _ hw,hb,hs,ht,smul_eq_mul,smul_eq_mul] at hc
  change A*1+B*0+C*e+g b ≤ 1/2*(A*1+B*v+C*e+g a) + 1/2*(A*1+B*(-v)+C*e+g a) at hc
  linarith only [hc]

theorem entropy_factor_continuous {γ : ℝ} (hg : 1 < γ) (E : State → ℝ)
    (h : ConvexOn ℝ {u | Physical γ u} E) (A B C : ℝ) (g : ℝ → ℝ)
    (he : ∀ u, Physical γ u → E u = A * u 0 + B * u 1 + C * u 2 + g (entropy γ u)) :
    Continuous g := by
  let U := fun s => triple 1 0 (exp s / (γ - 1))
  have hu : ContDiff ℝ ∞ U := by
    apply (contDiff_piLp _).mpr
    intro i
    fin_cases i
    · exact contDiff_const (c := (1:ℝ))
    · exact contDiff_const (c := (0:ℝ))
    · exact contDiff_exp.div_const (γ - 1)
  have hc := (h.continuousOn (physical_open hg)).comp_continuous hu.continuous
    (fun s => (rest_entropy hg s).1)
  have heq : g = fun s => (E ∘ U) s - (A + C*(exp s / (γ - 1))) := by
    funext s
    obtain ⟨hp,hs⟩ := rest_entropy hg s
    rw [Function.comp_apply,he _ hp,hs]
    change g s = A*1+B*0+C*(exp s / (γ-1))+g s - _
    ring
  rw [heq]
  exact hc.sub (continuous_const.add (continuous_const.mul (continuous_exp.div_const _)))

end Glass
