import Next.ArgsError
import Next.ArgsBounds
import Next.UniformTaylor
import Mathlib.Tactic.Abel

open Set Filter
open scoped Topology
namespace Glass.Tilt

variable {M h A ε : ℝ} {X P : Labels}

theorem field_error (hx : admissible M X) (hp : slopeBox M P) (hm : 1 ≤ M)
    (ha : 0 < A) (he : 0 < ε)
    (f : (ℝ × ℝ × ℝ) → ℝ × ℝ) (hf : ContDiff ℝ 1 f)
    (hu : UniformContinuous (fderiv ℝ f)) (hd : ∀ p, ‖fderiv ℝ f p‖ ≤ A) (i : Bool) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (-h) h, ∀ x y : ℝ, |y-x| ≤ ρ →
      ‖f (localArgs X i (t,y)) - f (localArgs X i (t,x)) -
        (y-x) • fderiv ℝ f (localArgs X i (t,x)) (tangentArgs X P i (t,x))‖ ≤
      (ε*(3*M) + A*((3+8*M)*labelError h X P (3*ρ))) * |y-x| := by
  have hm' := lt_of_lt_of_le zero_lt_one hm
  obtain ⟨δ,hδ,hb⟩ := uniform_taylor f hf hu he
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (div_pos hδ (by positivity : 0 < 3*M)))] with ρ hρ
  intro t ht x y hy
  let q := localArgs X i (t,x)
  let z := localArgs X i (t,y)
  let u := tangentArgs X P i (t,x)
  let D := fderiv ℝ f q
  have hl : ‖z-q‖ ≤ 3*M*|y-x| := by
    rw [← dist_eq_norm_sub]
    exact hx.args_lip hm i t y x
  have hd₁ := hb q z (hl.trans (by
    rw [mul_comm]; exact ((le_div_iff₀ (by positivity : 0 < 3*M)).mp (hy.trans (show ρ < δ/(3*M) from hρ).le))))
  have hd₂ := (D.le_opNorm (z-q-(y-x) • u)).trans
    (mul_le_mul (hd q) (args_error hx hp hm i ht hy) (norm_nonneg _) ha.le)
  have hid : f z - f q - (y-x) • D u = (f z - f q - D (z-q)) +
      D (z-q-(y-x) • u) := by
    rw [map_sub D (z-q),map_smul]
    abel
  change ‖f z - f q - (y-x) • D u‖ ≤ _
  rw [hid,add_mul,mul_assoc ε,mul_assoc A]
  exact (norm_add_le _ _).trans
    (add_le_add (hd₁.trans (mul_le_mul_of_nonneg_left hl he.le)) hd₂)

theorem initial_error (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w)
    (hu : UniformContinuous (fderiv ℝ w)) (he : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x y : ℝ, |y-x| ≤ ρ →
    ‖((y,w y) : ℝ × ℝ) - (x,w x) - (y-x) • ((1,deriv w x) : ℝ × ℝ)‖ ≤ ε * |y-x| := by
  obtain ⟨δ,hδ,hb⟩ := uniform_taylor w hw hu he
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with ρ hρ
  intro x y hy
  have ht := hb x y (by rw [Real.norm_eq_abs]; exact hy.trans (show ρ < δ from hρ).le)
  rw [fderiv_eq_smul_deriv,Real.norm_eq_abs,Real.norm_eq_abs] at ht
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,mul_one,sub_self,norm_zero,Real.norm_eq_abs,max_le_iff]
  exact ⟨by positivity,ht⟩

end Glass.Tilt

