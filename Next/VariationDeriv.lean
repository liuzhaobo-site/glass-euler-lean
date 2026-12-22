import Next.FieldError
import Next.IntegralResidual
import Next.SmallRemainder
import Mathlib.Tactic.Ring

noncomputable section
open Set Filter
open scoped Topology
namespace Glass.Tilt

abbrev Velocities := Bool → (ℝ × ℝ × ℝ) → (ℝ × ℝ)

def transported (F : Velocities) (X : Labels) (i : Bool) : ℝ × ℝ → ℝ × ℝ :=
  F i ∘ localArgs X i

def variationField (F : Velocities) (X P : Labels) (i : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  fderiv ℝ (F i) (localArgs X i p) (tangentArgs X P i p)

def trajectoryEq (h : ℝ) (w : Bool → ℝ → ℝ) (F : Velocities) (X : Labels) :=
  ∀ i (t : ℝ), t ∈ Icc (-h) h → ∀ x, X i (t,x) =
    ((0,w i x) : ℝ × ℝ) + ∫ s in (0:ℝ)..t, transported F X i (s,x)

def variationEq (h : ℝ) (w : Bool → ℝ → ℝ) (F : Velocities) (X P : Labels) :=
  ∀ i (t : ℝ), t ∈ Icc (-h) h → ∀ x, P i (t,x) =
    ((1,deriv (w i) x) : ℝ × ℝ) + ∫ s in (0:ℝ)..t, variationField F X P i (s,x)

variable {A M h : ℝ} {X P : Labels} {w : Bool → ℝ → ℝ} {F : Velocities}

theorem trajectoryEq.orbit_eq (hq : trajectoryEq h w F X) (i : Bool) {t : ℝ}
    (ht : t ∈ Icc (-h) h) (x : ℝ) :
    orbit X i t x = (x,w i x) + ∫ s in (0:ℝ)..t, transported F X i (s,x) := by
  simp only [orbit,flowX,hq i t ht x,Prod.fst_add,Prod.snd_add,zero_add] <;> rfl

theorem residual_bound (hx : admissible M X) (hp : slopeBox M P) (hm : 1 ≤ M)
    (ha : 0 < A) (hh : 0 ≤ h)
    (hw : ∀ i, ContDiff ℝ 1 (w i)) (hu : ∀ i, UniformContinuous (fderiv ℝ (w i)))
    (hf : ∀ i, ContDiff ℝ 1 (F i)) (hv : ∀ i, UniformContinuous (fderiv ℝ (F i)))
    (hd : ∀ i p, ‖fderiv ℝ (F i) p‖ ≤ A)
    (hq : trajectoryEq h w F X) (hr : variationEq h w F X P)
    {ε : ℝ} (he : 0 < ε) (i : Bool) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (-h) h, ∀ x y : ℝ, |y-x| ≤ ρ →
      ‖residual X P i t x y‖ ≤
        ((1+3*M*h)*ε + A*(8*M+3)*h * labelError h X P (3*ρ)) * |y-x| := by
  have hmc := zero_le_one.trans hm
  have hV : Continuous (transported F X i) := (hf i).continuous.comp (hx.args_cont i)
  have hD : Continuous (variationField F X P i) :=
    ((hv i).continuous.comp (hx.args_cont i)).clm_apply (hp.args_cont hx i)
  filter_upwards [initial_error _ (hw i) (hu i) he,
    field_error (h := h) hx hp hm ha he _ (hf i) (hv i) (hd i) i] with ρ h₀ h₁
  intro t ht x y hy
  have hn := labelError_nonneg (hx.rates_bdd hm (hp.size hm) h (3*ρ))
  have hint := interval_residual (u := y-x) hh ht
    (by positivity : 0 ≤ (ε*(3*M) + A*((3+8*M)*labelError h X P (3*ρ))) * |y-x|)
    (hV.comp (continuous_id.prodMk (continuous_const (y := y))))
    (hV.comp (continuous_id.prodMk (continuous_const (y := x))))
    (hD.comp (continuous_id.prodMk (continuous_const (y := x))))
    (fun s hs => h₁ s hs x y hy)
  rw [residual,hq.orbit_eq i ht y,hq.orbit_eq i ht x,hr i t ht x,smul_add,
    add_sub_add_comm,add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add (h₀ x y hy) hint).trans ?_)
  exact le_of_eq (by ring)

theorem variation_deriv (hx : admissible M X) (hp : slopeBox M P) (hm : 1 ≤ M)
    (ha : 0 < A) (hh : 0 ≤ h) (hs : A*(8*M+3)*h ≤ 1/2)
    (hw : ∀ i, ContDiff ℝ 1 (w i)) (hu : ∀ i, UniformContinuous (fderiv ℝ (w i)))
    (hf : ∀ i, ContDiff ℝ 1 (F i)) (hv : ∀ i, UniformContinuous (fderiv ℝ (F i)))
    (hd : ∀ i p, ‖fderiv ℝ (F i) p‖ ≤ A)
    (hq : trajectoryEq h w F X) (hr : variationEq h w F X P)
    (i : Bool) {t : ℝ} (ht : t ∈ Icc (-h) h) (x : ℝ) :
    HasDerivAt (orbit X i t) (P i (t,x)) x := by
  have hb := hx.rates_bdd hm (hp.size hm) h
  have hm' := zero_le_one.trans hm
  refine orbit_deriv hb (small_remainder (C := 1+3*M*h)
    (by positivity : 0 ≤ A*(8*M+3)*h) (hs.trans_lt (by norm_num))
    (labelError_mono hb) (fun r _ => labelError_nonneg (hb r)) ?_) i ht x
  intro ε he
  have hb' := residual_bound hx hp hm ha hh hw hu hf hv hd hq hr he
  filter_upwards [hb' false,hb' true] with ρ hf₀ hf₁
  have hn := labelError_nonneg (hb (3*ρ))
  refine labelError_le (by positivity) ?_
  intro j
  cases j
  · exact fun t x y ht' => hf₀ t ht' x y
  · exact fun t x y ht' => hf₁ t ht' x y

end Glass.Tilt

