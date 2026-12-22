import DirMass12

/-! Saturation of the open-set variation forces a bounded representing
density to have unit modulus, including the zero-measure case. -/
noncomputable section
open Set MeasureTheory Filter
namespace Glass.EntropyLocal12
variable {L T : ℝ} {f : Test} {v : Plane} {μ : Measure Plane} {g : Plane → ℝ}

theorem VariationMeasure.abs_eq_one (hv : VariationMeasure L T f v μ)
    (hi : Integrable g μ) (hb : ∀ᵐ z ∂μ, |g z| ≤ 1)
    (he : ∀ ψ : Test, IsTest L T ψ → derivTest L T f v ψ = ∫ z, ψ z * g z ∂μ) :
    ∀ᵐ z ∂μ, |g z| = 1 := by
  have : IsFiniteMeasure μ := hv.1
  have hu : μ univ ≤ ENNReal.ofReal (∫ z, |g z| ∂μ) := by
    rw [hv.2.2 _ isOpen_univ]
    apply iSup_le
    rintro ⟨ψ,hψ,_,h₁⟩
    change ENNReal.ofReal (derivTest L T f v ψ) ≤ _
    rw [he ψ hψ]
    have hp : Integrable (fun z => ψ z * g z) μ := by
      have hi' := hi.mul_bdd (c := 1) (g := ψ) hψ.1.continuous.aestronglyMeasurable
        (Eventually.of_forall (fun z => by rw [Real.norm_eq_abs]; exact h₁ z))
      simpa only [mul_comm] using hi'
    apply ENNReal.ofReal_le_ofReal
    apply integral_mono hp hi.abs
    intro z
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (h₁ z))
  have h₁ := integrable_const (μ := μ) (1:ℝ)
  refine (integral_eq_iff_of_ae_le hi.abs h₁ hb).mp
    (le_antisymm (integral_mono_ae hi.abs h₁ hb) ?_)
  rw [integral_const,smul_eq_mul,mul_one,measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq
    (ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _))

theorem VariationMeasure.unit_polar (hv : VariationMeasure L T f v μ)
    (hm : Measurable g) (hi : Integrable g μ) (hb : ∀ᵐ z ∂μ, |g z| ≤ 1)
    (he : ∀ ψ : Test, IsTest L T ψ → derivTest L T f v ψ = ∫ z, ψ z * g z ∂μ) :
    ∃ w : Plane → ℝ, Measurable w ∧ Integrable w μ ∧ (∀ z, |w z| = 1) ∧
      ∀ ψ : Test, IsTest L T ψ → derivTest L T f v ψ = ∫ z, ψ z * w z ∂μ := by
  let w := fun z => if |g z| = 1 then g z else 1
  have hw : Measurable w := Measurable.ite
    ((continuous_abs.measurable.comp hm) (measurableSet_singleton (1:ℝ))) hm measurable_const
  have heq : g =ᵐ[μ] w := by
    filter_upwards [hv.abs_eq_one hi hb he] with z hz
    exact (ite_eq_left hz).symm
  refine ⟨w,hw,hi.congr heq,?_,?_⟩
  · intro z
    unfold w
    split
    · assumption
    simp
  intro ψ hψ
  rw [he ψ hψ]
  exact integral_congr_ae (heq.mono fun z hz => congrArg (ψ z * ·) hz)

end Glass.EntropyLocal12
