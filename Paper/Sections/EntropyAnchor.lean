import Paper.Sections.EntropyR
import Paper.Sections.Reconstruction
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! §8.2. Anchor the oscillation estimate at a point where the bottom
diagonal entry equals its spatial mean. No mean of logarithms is used. -/
open Set MeasureTheory Real
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {Z : ℝ → GasMatrix} {A : GasMatrix} {D C S₀ : ℝ}

theorem mean_entry_point (hc : Continuous Z) (ha : A = ∫ x in (0:ℝ)..1, Z x)
    (i j : Fin 3) : ∃ y ∈ Ioo (0:ℝ) 1, A i j = Z y i j := by
  let F := fun t => ∫ x in (0:ℝ)..t, Z x i j
  have he : Continuous (fun x => Z x i j) := hc.matrix_elem i j
  have hd (t : ℝ) : HasDerivAt F (Z t i j) t :=
    intervalIntegral.integral_hasDerivAt_right (he.intervalIntegrable 0 t)
      he.stronglyMeasurable.stronglyMeasurableAtFilter he.continuousAt
  have hf : Differentiable ℝ F := fun t => (hd t).differentiableAt
  obtain ⟨y,hy,hm⟩ := exists_deriv_eq_slope F zero_lt_one hf.continuous.continuousOn
    hf.differentiableOn
  have hi : IntegrableOn Z (Ioo 0 1) :=
    (hc.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
  have h0 : F 0 = 0 := by simp [F]
  rw [(hd y).deriv, h0, sub_zero, sub_zero, div_one] at hm
  refine ⟨y,hy,?_⟩
  rw [ha,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    gasMatrix_integral_apply hi,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  exact hm.symm

theorem entropy_anchor_point (hc : Continuous Z) (ha : A = ∫ x in (0:ℝ)..1, Z x) :
    ∃ y ∈ Icc (0:ℝ) 1, A 2 2 = Z y 2 2 := by
  obtain ⟨y,hy,he⟩ := mean_entry_point hc ha 2 2
  exact ⟨y,Ioo_subset_Icc_self hy,he⟩

theorem log_anchor (hc : Continuous Z) (ha : A = ∫ x in (0:ℝ)..1, Z x)
    (hd : ∀ x y, |log (Z x 2 2) - log (Z y 2 2)| ≤ D)
    (hb : |log (A 2 2) - S₀| ≤ C) :
    ∀ x, |log (Z x 2 2) - S₀| ≤ D+C := by
  obtain ⟨y,_,he⟩ := entropy_anchor_point hc ha
  rw [he] at hb
  intro x
  exact (abs_sub_le _ (log (Z y 2 2)) _).trans (add_le_add (hd x y) hb)

theorem mixR_log_anchor {ι : Type*} [Fintype ι] {γ V K : ℝ}
    (hg : 1 < γ) (q : ι → ℝ → ℝ) (R : ι → GasMatrix)
    (hm : ∀ i x, 0 ≤ q i x) (hi : ∀ i, Integrable (q i))
    (hv : (∑ i, ∫ x, q i x) ≤ 2*V) (hs : 2*V ≤ 1/2)
    (hlabel : ∀ i, R i = gasGenerator γ 0 (-1) 0 ∨ ∃ ε : ℝ, (ε = -1 ∨ ε = 1) ∧
      ∃ m ∈ Icc (0:ℝ) (2*V), R i = shockField γ ε m)
    (hk : (∑ i, if R i = gasGenerator γ 0 (-1) 0 then ∫ x, q i x else 0) ≤ K*V^3)
    (htri : ∀ x, ∃ h t s, Z x = triGroup h t s)
    (hp : ∀ x, 0 < Z x 2 2)
    (hz : ∀ x, HasDerivAt Z (Z x * mixR (fun i => q i x) R) x)
    (ha : A = ∫ x in (0:ℝ)..1, Z x) (hb : |log (A 2 2) - S₀| ≤ C) :
    ∀ x, |log (Z x 2 2) - S₀| ≤ (16*shockCoeff γ+K)*V^3+C :=
  log_anchor (continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt) ha
    (mixR_log_bound hg q R hm hi hv hs hlabel hk htri hp hz) hb

end Glass
