import TracePlane12
import JumpAE12

/-! An H¹-null exceptional set cannot hide any spatial jumps on
almost every time slice. Combine projection with the tracked tangents
and the physical entropy test, without assuming a BV chain rule. -/
noncomputable section
open Set Filter MeasureTheory
namespace Glass.JumpSign12
open New12

theorem ae_time_slices {P : ℝ × ℝ → Prop} (h : ∀ᵐ z ∂lengthOn univ, P z) :
    ∀ᵐ t : ℝ, ∀ x : ℝ, P (t,x) := by
  let π := fun y : EuclideanSpace ℝ (Fin 2) => (y 0,y 1)
  have hm : Measurable π :=
    ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.prodMk
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).measurable
  rw [lengthOn,Measure.restrict_univ] at h
  have he : ∀ᵐ y ∂(μH[1] : Measure (EuclideanSpace ℝ (Fin 2))), P (π y) :=
    ae_of_ae_map hm.aemeasurable h
  let B := {y | ¬ P (π y)}
  have hB : (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) B = 0 := ae_iff.mp he
  have hl := (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).lipschitzWith
  have h₀ := hl.hausdorffMeasure_image_le (d := 1) zero_le_one B
  rw [hB,mul_zero] at h₀
  rw [ae_iff,← hausdorffMeasure_real]
  refine measure_mono_null ?_ (nonpos_iff_eq_zero.mp h₀)
  intro t ht
  change ¬ ∀ x, P (t,x) at ht
  obtain ⟨x,hx⟩ := not_forall.mp ht
  exact ⟨!₂[t,x],hx,rfl⟩

variable {L T γ ρ : ℝ} {p : State} {U : Path}

def SliceSign (γ L : ℝ) (f : Profile) : Prop :=
  ∀ x ∈ Ioo 0 L, ∀ u v : State, Physical γ u → Physical γ v →
    SpatialTrace L f x u v →
    ∃ s : ℝ, s • (v-u) = flux γ v - flux γ u ∧
      0 ≤ -s * (entropy γ v - entropy γ u)

theorem slice_sign_ae (hg : 1 < γ) (hm : StripMeasurable L T U)
    (hb : Budget L T p ρ U) (hl : TimeLip L T U) (hj : LiuAE γ L T U) :
    ∀ᵐ t ∂dx T, SliceSign γ L (U t) := by
  filter_upwards [ae_restrict_of_ae (ae_time_slices hj),
    ae_restrict_of_ae (slice_tangents_ae hl),ae_restrict_mem measurableSet_Ioo] with t ht hh he
  intro x hx u v hu hv h
  by_cases eq : u = v
  · subst v
    exact ⟨0,by simp,by simp⟩
  obtain ⟨s,hs⟩ := hh he x u v eq h
  obtain ⟨hR,hL⟩ := (ht x ⟨he,hx⟩).2 u v s hu hv eq (hs.tangent hm hb he hx)
  refine ⟨s,hR,?_⟩
  by_cases h₀ : s = 0
  · simp [h₀]
  exact (jump_all_pairs hg hu hv hR).mp
    ((liu_entropy hg hu hv eq h₀ hR).1.mp (hL.resolve_left h₀))

end Glass.JumpSign12
