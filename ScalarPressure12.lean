import PressureTime12
import PressureTV12
import Crop12
import Paper.Sections.ConeIntegral

/-! The scalar essential variation on slices controls the space-time
translation seminorm. The slice representatives may be selected
independently because only the upper integral is used. -/
noncomputable section
open Set MeasureTheory Filter Real Glass.New12
open scoped ENNReal
namespace Glass.EntropyLocal12

variable {L T h γ J ρ C r : ℝ} {U : Path} {p : State}

theorem scalar_translation (hh : 0 < h) (hl : h < L) (f : ℝ → ℝ) :
    ENNReal.ofReal (∫ x, |f (x+h) - f x| ∂dx (L-h)) ≤ ENNReal.ofReal h * scalarTV L f := by
  let e : ℝ → State := fun r => PiLp.single 2 (0 : Fin 3) r
  have hd : Isometry e := by
    intro x y
    simp only [e,PiLp.edist_single_same]
  have hv : tv L (e ∘ f) ≤ scalarTV L f := by
    unfold tv scalarTV
    apply le_iInf
    rintro ⟨g,hg⟩
    have he : SliceEq L (e ∘ f) (e ∘ g) := by
      unfold SliceEq
      filter_upwards [hg] with x hx using congrArg e hx
    refine (iInf_le (fun t : {t : Profile // SliceEq L (e ∘ f) t} =>
      eVariationOn t.val (Ioo 0 L)) ⟨e ∘ g,he⟩).trans ?_
    simpa using (hd.lipschitzWith.lipschitzOnWith (s := univ)).comp_eVariationOn_le
      (show MapsTo g (Ioo 0 L) univ from fun _ _ => mem_univ _)
  by_cases ht : scalarTV L f = ∞
  · rw [ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hh).ne']
    exact le_top
  have he (x) : |f (x+h)-f x| = ‖(e ∘ f) (x+h)-(e ∘ f) x‖ := by
    rw [← dist_eq_norm_sub,Function.comp_apply,Function.comp_apply,hd.dist_eq,Real.dist_eq]
  simp_rw [he]
  rw [← ENNReal.ofReal_toReal ht,← ENNReal.ofReal_mul hh.le]
  apply ENNReal.ofReal_le_ofReal
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have heps : 0 < (scalarTV L f).toReal + ε/h :=
    add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (div_pos hε hh)
  refine (tv_translation hh hl heps (hv.trans ?_)).trans_eq ?_
  · exact (ENNReal.ofReal_toReal ht).symm.trans_le (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right (div_pos hε hh).le))
  · rw [mul_add,mul_div_cancel₀ _ hh.ne']

def logP (γ : ℝ) (U : Path) : Test := fun z => log (pressure γ (U z.1 z.2))

theorem logP_integrable (hu : Admissible γ L T U) : IntegrableOn (logP γ U) (strip L T) := by
  let E := fun u => log (pressure γ u)
  have hc (i : Fin 3) : Measurable (fun u : State => u i) :=
    (EuclideanSpace.proj i : State →L[ℝ] ℝ).continuous.measurable
  have hm : Measurable E := ((measurable_const.div (hc 0)).mul
    ((hc 2).sub (((hc 1).pow_const 2).div_const 2))).log
  have he : ContinuousOn E {u | Physical γ u} :=
    ((pressure_smooth γ).log (fun _ h => h.2.ne')).continuousOn
  unfold logP
  simpa only [mul_one,E] using strip_integrable hu hm he (continuous_const (y := (1:ℝ)))

theorem difference_integrable (hu : Admissible γ L T U) (hh : 0 ≤ h) :
    IntegrableOn (fun z => |log (pressure γ (U z.1 (z.2+h))) -
      log (pressure γ (U z.1 z.2))|) (strip (L-h) T) := by
  have h' := crop_admissible le_rfl hh (by simp : (0:ℝ)+T ≤ T)
    (by linarith : h+(L-h) ≤ L) hu
  have h₁ := logP_integrable h'
  have h₂ := (logP_integrable hu).mono_set
    (Set.prod_mono (Subset.refl _) (Ioo_subset_Ioo le_rfl (sub_le_self L hh)))
  unfold IntegrableOn
  simpa only [logP,crop,zero_add,add_comm h,Pi.sub_apply] using (h₁.sub h₂).abs

def totalVariation (γ L T : ℝ) (U : Path) : ℝ≥0∞ :=
  ∫⁻ t, scalarTV L (fun x => log (pressure γ (U t x))) ∂dx T

theorem pressure_of_slices (hu : Admissible γ L T U)
    (hj : totalVariation γ L T U ≠ ∞) :
    PressureTV γ L T U (totalVariation γ L T U).toReal := by
  intro h hh hl
  have hi := difference_integrable hu hh.le
  rw [IntegrableOn,Measure.volume_eq_prod,strip,← Measure.prod_restrict] at hi
  have hnn : 0 ≤ h*(totalVariation γ L T U).toReal :=
    mul_nonneg hh.le ENNReal.toReal_nonneg
  unfold dx
  rw [← ENNReal.ofReal_le_ofReal_iff hnn,ENNReal.ofReal_mul hh.le,
    ENNReal.ofReal_toReal hj,ofReal_integral_eq_lintegral_ofReal hi.integral_prod_left
      (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _),
    totalVariation,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun t => scalar_translation hh hl (fun x => log (pressure γ (U t x)))

theorem gain_of_slices (h : LocalGain γ p r C) (hL : 0 < L) (hT : 0 < T)
    (hρ : 0 < ρ) (hr : ρ ≤ r) (hu : Admissible γ L T U) (hb : Budget L T p ρ U)
    (hj : totalVariation γ L T U ≠ ∞) :
    (∫ x, entropy γ (U T x) - entropy γ (U 0 x) ∂dx L) ≤
      C*ρ^2*(totalVariation γ L T U).toReal :=
  h L T ρ _ hL hT hρ hr ENNReal.toReal_nonneg U hu hb (pressure_of_slices hu hj)

end Glass.EntropyLocal12
