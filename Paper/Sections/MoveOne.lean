import Paper.Sections.PrimitiveSum
import Paper.Sections.LocalPrimitive

/-! §9.3. Transfer the scalar allocation back from an integrated
column to its source. Both signed densities share a short interval.
Their difference has zero integral over the entire real line. -/
open Set MeasureTheory Real
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {ω a K : ℝ} {p : ℝ → ℝ} {g : ℝ → GasMatrix}

theorem move_one_integrable (hp : Integrable p) (hg : Integrable g) :
    Integrable (fun x => (∫ y, p y) • g x - p x • (∫ y, g y)) :=
  (hg.smul (∫ y,p y)).sub (hp.smul_const (∫ y,g y))

theorem move_one (hw : 0 ≤ ω) (hp : Integrable p) (hg : Integrable g)
    (hK : (∫ x, ‖g x‖) ≤ K)
    (hsp : ∀ᵐ x, p x ≠ 0 → |x-a| ≤ 4*√ω)
    (hsg : ∀ᵐ x, g x ≠ 0 → |x-a| ≤ 4*√ω) :
    PrimitiveBound (fun x => (∫ y,p y) • g x - p x • (∫ y,g y))
      (16*√ω*K*(∫ y, |p y|)) := by
  let f := fun x => (∫ y, p y) • g x - p x • (∫ y, g y)
  have hi : Integrable f := move_one_integrable hp hg
  have hz : (∫ x, f x) = 0 := by
    unfold f
    have hsm : Integrable (fun x => (∫ y,p y) • g x) := hg.smul (∫ y,p y)
    rw [integral_sub hsm (hp.smul_const (∫ y,g y)),integral_smul,
      integral_smul_const,sub_self]
  have hs : ∀ᵐ x, x ∉ Icc (a-4*√ω) (a+4*√ω) → f x = 0 := by
    filter_upwards [hsp,hsg] with x hp' hg'
    intro hx
    have h : ¬ |x-a| ≤ 4*√ω := by
      intro he
      apply hx
      constructor <;> linarith only [abs_le.mp he]
    have h₁ : p x = 0 := by_contra fun h₁ => h (hp' h₁)
    have h₂ : g x = 0 := by_contra fun h₂ => h (hg' h₂)
    simp [f,h₁,h₂]
  obtain ⟨hi',hb⟩ := local_primitive hi hz hs
  refine ⟨_,hi'.integrableOn,hb.trans ?_,fun _ _ _ _ =>
    intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn⟩
  have hpn : 0 ≤ ∫ y, |p y| := integral_nonneg fun _ => abs_nonneg _
  have hgn : 0 ≤ ∫ x, ‖g x‖ := integral_nonneg fun _ => norm_nonneg _
  have hpi : ‖∫ x, p x‖ ≤ ∫ y, |p y| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm p (μ := volume)
  have hgi : ‖∫ x, g x‖ ≤ K := (norm_integral_le_integral_norm _).trans hK
  have hnorm : (∫ x, ‖f x‖) ≤ 2*K*(∫ y, |p y|) := by
    have h₁ := hg.norm.const_mul ‖∫ y, p y‖
    have h₂ := hp.abs.mul_const ‖∫ y, g y‖
    calc
      _ ≤ ∫ x, (‖∫ y, p y‖ * ‖g x‖ + |p x| * ‖∫ y, g y‖) := by
        refine integral_mono hi.norm (h₁.add h₂) fun x => ?_
        simpa only [norm_smul,Real.norm_eq_abs] using
          norm_sub_le ((∫ y, p y) • g x) (p x • (∫ y, g y))
      _ ≤ _ := by
        rw [integral_add h₁ h₂,integral_const_mul,integral_mul_const]
        exact (add_le_add (mul_le_mul hpi hK hgn hpn)
          (mul_le_mul_of_nonneg_left hgi hpn)).trans_eq (by ring)
  rw [show a+4*√ω-(a-4*√ω) = 8*√ω by ring]
  have hsqrt : 0 ≤ √ω := Real.sqrt_zero.ge.trans (Real.sqrt_le_sqrt hw)
  exact (mul_le_mul_of_nonneg_left hnorm (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hsqrt)).trans_eq
    (by ring)

end Glass
