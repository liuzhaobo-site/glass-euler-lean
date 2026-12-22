import Paper.Sections.PhysicalWeak
import Paper.Sections.WaitConst

/-! The affine part of a classified entropy pair contributes zero to
the weak formulation. Only the scalar function of entropy remains. -/
open Set MeasureTheory Metric Filter
namespace Glass
variable {U : Path} {γ L T ρ : ℝ} {p : State} {φ : Test} {E Q : State → ℝ}

theorem bounded_state_integral {F : State → ℝ} (hm : StripMeasurable L T U)
    (hb : ∀ᵐ z ∂volume.restrict (strip L T), U z.1 z.2 ∈ closedBall p ρ)
    (hf : Measurable F) (hc : ContinuousOn F (closedBall p ρ)) :
    IntegrableOn (fun z => F (U z.1 z.2)) (strip L T) := by
  have : IsFiniteMeasure (volume.restrict (strip L T)) := by
    rw [Measure.volume_eq_prod,strip,← Measure.prod_restrict]
    infer_instance
  obtain ⟨A,hA⟩ := (isCompact_closedBall p ρ).exists_bound_of_continuousOn hc
  refine (integrable_const A).mono'
    (hf.comp_aemeasurable hm.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [hb] with z hz using hA _ hz

private theorem constant_flux_zero (hL : 0 < L) (hT : 0 < T)
    (hp : IsTest L T φ) (D : ℝ) :
    IntegrableOn (fun z => D * fderiv ℝ φ z (0,1)) (strip L T) ∧
    (∫ z in strip L T, D * fderiv ℝ φ z (0,1)) = 0 := by
  have h : volume.restrict (strip L T) = volume.restrict (Ico 0 T ×ˢ Ioo 0 L) := by
    rw [strip,Measure.volume_eq_prod,← Measure.prod_restrict,restrict_Ioo_eq_restrict_Ico,
      Measure.prod_restrict]
  unfold IntegrableOn
  rw [h]
  simpa only [IntegrableOn,zero_mul,zero_add,integral_zero,neg_zero] using
    constant_tail hL hT.le hp 0 D

theorem classified_weak (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hm : StripMeasurable L T U)
    (hb : ∀ᵐ z ∂volume.restrict (strip L T), U z.1 z.2 ∈ closedBall p ρ)
    (hw : PhysicalWeak γ L T U) (A B C D : ℝ) (g : ℝ → ℝ) (hc : Continuous g)
    (he : ∀ u, Physical γ u → E u = A*u 0+B*u 1+C*u 2+g (entropy γ u))
    (hq : ∀ u, Physical γ u → Q u = A*flux γ u 0+B*flux γ u 1+C*flux γ u 2+D)
    (hp : IsTest L T φ) :
    weak L T U E Q φ =
      ∫ z in strip L T, g (entropy γ (U z.1 z.2)) * fderiv ℝ φ z (1,0) := by
  have hi {F : State → ℝ} (hf : Measurable F) (h : ContinuousOn F (closedBall p ρ))
      (w : ℝ × ℝ) :
      IntegrableOn (fun z => F (U z.1 z.2) * fderiv ℝ φ z w) (strip L T) := by
    have hd : Continuous (fun z => fderiv ℝ φ z w) :=
      (hp.1.continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨M,hM⟩ := (hp.2.1.fderiv_apply ℝ w).exists_bound_of_continuous hd
    exact Integrable.mul_bdd (bounded_state_integral hm hb hf h)
      hd.aestronglyMeasurable (Eventually.of_forall hM)
  let J := fun (i : Fin 3) (z : ℝ × ℝ) => U z.1 z.2 i * fderiv ℝ φ z (1,0) +
    flux γ (U z.1 z.2) i * fderiv ℝ φ z (0,1)
  have hj (i : Fin 3) : IntegrableOn (J i) (strip L T) := by
    have h : Continuous (fun u : State => u i) :=
      (EuclideanSpace.proj i : State →L[ℝ] ℝ).continuous
    exact (hi h.measurable h.continuousOn (1,0)).add
      (hi (h.measurable.comp (flux_measurable γ))
        (h.comp_continuousOn ((flux_smooth γ).continuousOn.mono hk)) (0,1))
  have hw' (i : Fin 3) : (∫ z in strip L T, J i z) = 0 := hw.1 i φ hp
  let G := fun z : ℝ × ℝ => g (entropy γ (U z.1 z.2)) * fderiv ℝ φ z (1,0)
  have hG : IntegrableOn G (strip L T) :=
    hi (hc.measurable.comp (entropy_measurable γ))
      (hc.comp_continuousOn ((entropy_smooth hg).continuousOn.mono hk)) (1,0)
  obtain ⟨hD,hD'⟩ := constant_flux_zero hL hT hp D
  have hA := (hj 0).const_mul A
  have hB := (hj 1).const_mul B
  have hC := (hj 2).const_mul C
  calc
    _ = ∫ z in strip L T, A * J 0 z + B * J 1 z + C * J 2 z +
        D * fderiv ℝ φ z (0,1) + G z := by
      apply integral_congr_ae
      filter_upwards [hb] with z hz
      dsimp only [J,G]
      rw [he _ (hk hz),hq _ (hk hz)]
      ring
    _ = _ := by
      rw [integral_add (((hA.fun_add hB).fun_add hC).fun_add hD) hG,
        integral_add ((hA.fun_add hB).fun_add hC) hD,integral_add (hA.fun_add hB) hC,
        integral_add hA hB,hD']
      simp only [integral_const_mul,hw',mul_zero,zero_add]
      rfl

end Glass
