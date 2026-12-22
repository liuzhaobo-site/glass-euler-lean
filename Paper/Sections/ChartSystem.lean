import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Set Filter
open scoped Topology
namespace Glass
abbrev ChartFn := ℝ → ℝ → ℝ → ℝ

def ChartSystem (γ : ℝ) (e q : ChartFn) : Prop :=
  ∀ {τ v P : ℝ}, 0 < τ → 0 < P → ∃ a b c : ℝ,
    HasDerivAt (fun t => e t v P) a τ ∧
    HasDerivAt (fun t => e τ t P) b v ∧
    HasDerivAt (fun t => e τ v t) c P ∧
    HasDerivAt (fun t => q t v P) 0 τ ∧
    HasDerivAt (fun t => q τ t P) (-a+γ*P/τ*c) v ∧
    HasDerivAt (fun t => q τ v t) b P

theorem pos_constant {f : ℝ → ℝ} {x y : ℝ}
    (h : ∀ t : ℝ, 0 < t → HasDerivAt f 0 t) (hx : 0 < x) (hy : 0 < y) :
    f x = f y :=
  isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun t ht => (h t ht).differentiableAt.differentiableWithinAt)
    (fun {t} ht => (h t ht).deriv) hx hy

theorem real_constant {f : ℝ → ℝ} (h : ∀ t : ℝ, HasDerivAt f 0 t) (x y : ℝ) :
    f x = f y := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
      (fun t => (h t).deriv) x y

namespace ChartSystem
variable {γ τ P : ℝ} {e q : ChartFn} (h : ChartSystem γ e q)
include h

theorem volume (ht : 0 < τ) (hp : 0 < P) (v : ℝ) : q τ v P = q 1 v P := by
  refine pos_constant (f := fun t => q t v P) ?_ ht one_pos
  intro t ht'
  obtain ⟨_,_,_,_,_,_,hd,_⟩ := h (v := v) ht' hp
  exact hd

theorem velocity_diff (ht : 0 < τ) (hp : 0 < P) (v : ℝ) :
    e τ v P - e τ 0 P = e 1 v P - e 1 0 P := by
  have hd (w : ℝ) : HasDerivAt (fun w => e τ w P - e 1 w P) 0 w := by
    obtain ⟨_,b,_,_,h₁,_,_,_,hq⟩ := h (v := w) ht hp
    obtain ⟨_,b',_,_,h₂,_,_,_,hq'⟩ := h (v := w) one_pos hp
    have he : (fun t => q τ w t) =ᶠ[𝓝 P] fun t => q 1 w t := by
      filter_upwards [lt_mem_nhds hp] with t ht' using h.volume ht ht' w
    have hb : b = b' := (hq.congr_of_eventuallyEq he.symm).unique hq'
    have hh := h₁.sub h₂
    rw [hb,sub_self] at hh
    exact hh
  linarith [real_constant hd v 0]

theorem differences (ht : 0 < τ) (hp : 0 < P) (v : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun x => e 1 v x - e 1 0 x) d P ∧
      HasDerivAt (fun x => q 1 x P) (deriv (fun x => q 1 x P) 0 + γ*P/τ*d) v := by
  obtain ⟨a,_,c,ha,_,hc,_,hv,_⟩ := h (v := v) ht hp
  obtain ⟨a₀,_,c₀,ha₀,_,hc₀,_,hv₀,_⟩ := h (v := 0) ht hp
  have h₁ : (fun _ => e 1 v P - e 1 0 P) =ᶠ[𝓝 τ] fun x => e x v P - e x 0 P := by
    filter_upwards [lt_mem_nhds ht] with x hx using (h.velocity_diff hx hp v).symm
  have h₂ : (fun x => e 1 v x - e 1 0 x) =ᶠ[𝓝 P] fun x => e τ v x - e τ 0 x := by
    filter_upwards [lt_mem_nhds hp] with x hx using (h.velocity_diff ht hx v).symm
  have he := ((ha.sub ha₀).congr_of_eventuallyEq h₁).unique (hasDerivAt_const τ _)
  have hq : (fun x => q 1 x P) = fun x => q τ x P := funext (fun x => (h.volume ht hp x).symm)
  refine ⟨c-c₀,(hc.sub hc₀).congr_of_eventuallyEq h₂,?_⟩
  rw [hq,hv₀.deriv,show -a₀ + γ*P/τ*c₀ + γ*P/τ*(c-c₀) = -a+γ*P/τ*c by linarith]
  exact hv

theorem decouple (hg : 1 < γ) (hp : 0 < P) (v : ℝ) :
    HasDerivAt (fun x => e 1 v x - e 1 0 x) 0 P ∧
    HasDerivAt (fun x => q 1 x P) (deriv (fun x => q 1 x P) 0) v := by
  obtain ⟨d,h₁,hv⟩ := h.differences one_pos hp v
  obtain ⟨d',h₂,hw⟩ := h.differences (by norm_num : (0:ℝ)<2) hp v
  have he := h₁.unique h₂
  subst d'
  have he' : γ*P*d = 0 := by linarith [hv.unique hw]
  have hz := (mul_eq_zero.mp he').resolve_left (mul_pos (by linarith : 0 < γ) hp).ne'
  simpa only [hz,mul_zero,add_zero] using And.intro h₁ hv


theorem affine_v (hg : 1 < γ) (hp : 0 < P) (v : ℝ) :
    q 1 v P = (q 1 1 P - q 1 0 P)*v + q 1 0 P := by
  let K := deriv (fun x => q 1 x P) 0
  have h' (x : ℝ) : HasDerivAt (fun x => q 1 x P - K*x) 0 x := by
    have hx : HasDerivAt (fun t => q 1 t P) K x := (h.decouple hg hp x).2
    have he := hx.sub ((hasDerivAt_id' x).const_mul K)
    rw [mul_one,sub_self] at he
    exact he
  have hb (x : ℝ) : q 1 x P - K*x = q 1 0 P := by
    simpa only [mul_zero,sub_zero] using real_constant h' x 0
  have hn : q 1 1 P - q 1 0 P = K := by linarith [hb 1]
  rw [hn]
  linarith [hb v]

theorem affine_p (hg : 1 < γ) (hp : 0 < P) (v : ℝ) :
    q 1 v P = (q 1 v 2 - q 1 v 1)*(P-1) + q 1 v 1 := by
  let K := deriv (fun x => e 1 x 1) v
  have hd (y : ℝ) (hy : 0 < y) : HasDerivAt (fun x => q 1 v x - K*x) 0 y := by
    obtain ⟨_,b,_,_,hb,_,_,_,hq⟩ := h (v := v) one_pos hy
    have heq : (fun w => e 1 w y - e 1 0 y) = fun w => e 1 w 1 - e 1 0 1 := by
      funext w
      exact pos_constant (f := fun z => e 1 w z - e 1 0 z)
        (fun z hz => (h.decouple hg hz w).1) hy one_pos
    have he := hb.sub_const (e 1 0 y)
    rw [heq] at he
    have hk : b = K := by
      have hu := he.add_const (e 1 0 1)
      simp only [sub_add_cancel] at hu
      exact hu.deriv.symm
    have hh := hq.sub ((hasDerivAt_id' y).const_mul K)
    rw [hk,mul_one,sub_self] at hh
    exact hh
  have h₂ := pos_constant hd (by norm_num : (0:ℝ)<2) one_pos
  have hk : q 1 v 2 - q 1 v 1 = K := by linarith
  rw [hk]
  linarith [pos_constant hd hp one_pos]

theorem bilinear (hg : 1 < γ) :
    ∃ A B C D : ℝ, ∀ τ v P, 0 < τ → 0 < P →
      q τ v P = A * (-v) + B * P + C * (P*v) + D := by
  let b := q 1 0 2 - q 1 0 1
  let c := q 1 1 2 - q 1 1 1 - b
  refine ⟨c - (q 1 1 1 - q 1 0 1), b,c,q 1 0 1 - b, ?_⟩
  intro t v p ht hp
  rw [h.volume ht hp,h.affine_v hg hp v,h.affine_p hg hp 1,h.affine_p hg hp 0]
  dsimp [b,c]
  ring

end ChartSystem
end Glass
