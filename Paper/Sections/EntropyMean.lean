import Paper.Sections.MeanDrift
import Paper.Sections.ColumnEntries

/-! §8.2. The (2,2) matrix entry in zero-based indices is the spatial
mean of exp S. The triangular last row prevents contributions of size V
from the other entries of the flux. -/
open Set MeasureTheory Filter Real
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H B K V S₀ : ℝ} {P : GasMatrix} {A : ℝ → GasMatrix}
    {Z Φ : ℝ → ℝ → GasMatrix}

theorem entropy_mean_flux {U F : ℝ → GasMatrix} (hb : 0 ≤ B)
    (hc : Continuous U) (hf : Continuous F) (hu : ∀ x, ‖U x‖ ≤ B)
    (ht : ∀ x, ∃ h t s : ℝ, U x = triGroup h t s)
    (hi : Integrable (fun x => F x 2 2)) (hk : (∫ x, |F x 2 2|) ≤ K*V^3) :
    |(∫ x in (0:ℝ)..1, U x * F x) 2 2| ≤ B*(K*V^3) := by
  let G := (Ioc (0:ℝ) 1).indicator (fun x => U x * F x)
  have hG : Integrable G := (integrable_indicator_iff measurableSet_Ioc).mpr
    (((hc.mul hf).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self)
  have hbound (x : ℝ) : ‖G x 2 2‖ ≤ B*|F x 2 2| := by
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ Ioc (0:ℝ) 1
    · have he : G x 2 2 = U x 2 2 * F x 2 2 := by
        obtain ⟨a,b,c,he⟩ := ht x
        rw [show G x = U x * F x from indicator_of_mem hx _, he]
        simp [triGroup,Matrix.mul_apply,Fin.sum_univ_succ]
      rw [he,abs_mul]
      exact mul_le_mul_of_nonneg_right ((gasMatrix_entry_le _ _ _).trans (hu x)) (abs_nonneg _)
    · rw [show G x = 0 from indicator_of_notMem hx _,Matrix.zero_apply,abs_zero]
      exact mul_nonneg hb (abs_nonneg _)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc,
    gasMatrix_integral_entry hG, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le (hi.abs.const_mul B) (ae_of_all _ hbound)).trans
    (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hk hb)

theorem entropy_mean_drift (hH : 0 ≤ H) (hb : 0 ≤ B) (hk : 0 ≤ K) (hv : 0 ≤ V)
    (ha : AbsolutelyContinuousOnInterval A 0 H) (h₀ : A 0 = P)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 H), deriv A t = -(∫ x in (0:ℝ)..1, Z t x * Φ t x))
    (hz : ∀ t ∈ Icc 0 H, Continuous (Z t) ∧ Continuous (Φ t) ∧
      (∀ x, ‖Z t x‖ ≤ B) ∧ (∀ x, ∃ h y s : ℝ, Z t x = triGroup h y s) ∧
      Integrable (fun x => Φ t x 2 2) ∧ (∫ x, |Φ t x 2 2|) ≤ K*V^3) :
    ∀ t ∈ Icc 0 H, |A t 2 2-P 2 2| ≤ H*B*K*V^3 := by
  let ev : GasMatrix →L[ℝ] ℝ :=
    { toFun := fun M => M 2 2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_id.matrix_elem 2 2 }
  have he : ∀ᵐ u ∂volume.restrict (Icc 0 H), ‖deriv (ev ∘ A) u‖ ≤ B*(K*V^3) := by
    filter_upwards [hd,ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae ha.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with u hu hm hdiff
    have hu' : u ∈ uIcc 0 H := by rwa [uIcc_of_le hH]
    rw [(ev.hasFDerivAt.comp_hasDerivAt u (hdiff hu').hasDerivAt).deriv,hu,
      map_neg,norm_neg,Real.norm_eq_abs]
    obtain ⟨hc,hf,hb',ht,hi,hl⟩ := hz u hm
    exact entropy_mean_flux hb hc hf hb' ht hi hl
  intro t ht
  have hsub : uIcc 0 t ⊆ uIcc 0 H := by
    rw [uIcc_of_le ht.1,uIcc_of_le hH]
    exact Icc_subset_Icc_right ht.2
  have hl := ac_drift ht.1 (ev.lipschitzWith.comp_absolutelyContinuousOnInterval (ha.mono hsub))
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) he)
  rw [Function.comp_apply,Function.comp_apply,h₀,Real.norm_eq_abs,sub_zero] at hl
  exact hl.trans ((mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ B*(K*V^3))).trans_eq
    (by ring))

/-- Convert the logarithm of the mean using the half-size margin.
The mean entry, rather than the mean of the entropy, is controlled above. -/
theorem entropy_mean_log (hp : P 2 2 = exp S₀) (hs : H*B*K*V^3 ≤ P 2 2 / 2)
    (hd : ∀ t ∈ Icc 0 H, |A t 2 2-P 2 2| ≤ H*B*K*V^3) :
    ∀ t ∈ Icc 0 H, |log (A t 2 2)-S₀| ≤ (2*H*B*K/P 2 2)*V^3 := by
  have hp' : 0 < P 2 2 := hp.symm ▸ exp_pos S₀
  intro t ht
  set D := H*B*K*V^3
  have hx : |A t 2 2-P 2 2| ≤ D := hd t ht
  have hD := (abs_nonneg _).trans hx
  have aux (x y : ℝ) (hx : P 2 2/2 ≤ x) (hy : P 2 2/2 ≤ y) (hl : x-y ≤ D) :
      log x - log y ≤ (2*H*B*K/P 2 2)*V^3 := by
    have h₁ : 0 < x := by linarith
    have h₂ : 0 < y := by linarith
    calc
      _ = log (x/y) := (log_div h₁.ne' h₂.ne').symm
      _ ≤ x/y-1 := log_le_sub_one_of_pos (div_pos h₁ h₂)
      _ = (x-y)/y := by rw [sub_div,div_self h₂.ne']
      _ ≤ D/(P 2 2/2) := (div_le_div_of_nonneg_right hl h₂.le).trans
        (div_le_div_of_nonneg_left hD (by positivity) hy)
      _ = _ := by unfold D; ring
  have ha : P 2 2/2 ≤ A t 2 2 := by linarith [(abs_le.mp hx).1]
  have hh := half_le_self hp'.le
  have he : log (P 2 2) = S₀ := by rw [hp,log_exp]
  rw [← he,abs_le]
  exact ⟨by linarith only [aux _ _ hh ha (by linarith [(abs_le.mp hx).1])],
    aux _ _ ha hh (abs_le.mp hx).2⟩

end Glass
