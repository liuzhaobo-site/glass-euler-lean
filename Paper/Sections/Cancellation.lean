import Paper.Sections.LieDefs
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
namespace Glass
/-- Translation cancels separately for every translated mass times any
entry of its generator. The time derivative of the generator is retained. -/
theorem cancel_transport {m Y φ R : ℝ → ℝ} {s x a c d b : ℝ}
    (hm : HasDerivAt m a s) (hY : HasDerivAt Y c s)
    (hφ : HasDerivAt φ d (x-Y s)) (hR : HasDerivAt R b s) :
    deriv (fun t => m t * φ (x-Y t) * R t) s +
    deriv (fun y => c * (m s * φ (y-Y s) * R s)) x =
    (a*R s + m s*b)*φ (x-Y s) := by
  have hp := hφ.comp s ((hasDerivAt_const s x).sub hY)
  have hq := hφ.comp x ((hasDerivAt_id' x).sub_const (Y s))
  refine (congrArg₂ (· + ·) ((hm.mul hp).mul hR).deriv
    (((hq.const_mul (m s)).mul_const (R s)).const_mul c).deriv).trans ?_
  simp only [Function.comp_apply, Pi.sub_apply,Pi.mul_apply]
  ring


theorem cancel_family {ι : Type*} [Fintype ι] (m Y φ R : ι → ℝ → ℝ)
    (s x : ℝ) (a c d b : ι → ℝ) (hm : ∀ l, HasDerivAt (m l) (a l) s)
    (hY : ∀ l, HasDerivAt (Y l) (c l) s)
    (hφ : ∀ l, HasDerivAt (φ l) (d l) (x-Y l s)) (hR : ∀ l, HasDerivAt (R l) (b l) s) :
    deriv (fun t => ∑ l, m l t * φ l (x-Y l t) * R l t) s +
    deriv (fun y => ∑ l, c l * (m l s * φ l (y-Y l s) * R l s)) x =
    ∑ l, (a l*R l s + m l s*b l)*φ l (x-Y l s) := by
  have hp (l : ι) := (hφ l).comp s ((hasDerivAt_const s x).sub (hY l))
  have hq (l : ι) := (hφ l).comp x ((hasDerivAt_id' x).sub_const (Y l s))
  rw [deriv_fun_sum,deriv_fun_sum,← Finset.sum_add_distrib]
  · exact Finset.sum_congr rfl fun l _ => cancel_transport (hm l) (hY l) (hφ l) (hR l)
  · exact fun l _ =>
      ((((hq l).const_mul (m l s)).mul_const (R l s)).const_mul (c l)).differentiableAt
  · exact fun l _ => (((hm l).mul (hp l)).mul (hR l)).differentiableAt

end Glass
