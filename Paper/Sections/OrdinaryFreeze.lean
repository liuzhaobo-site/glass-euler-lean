import Paper.Sections.FrozenLip
import Paper.Sections.TrialSystem
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! §9.3. At an ordinary d centre the frozen flux is exactly zero.
The error is controlled by the density-weighted matrix oscillation
alone. No derivative of the test function is needed here. -/
noncomputable section
open MeasureTheory Set Real Filter
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ : ℝ} {P : GasMatrix}

/-- The measure can be restricted to a subinterval. The centre need not
belong to that subinterval, so its proximity is required separately. -/
theorem ordinary_freeze (hg : 1 < γ) (hh : P 0 0 ≠ 0) (hs : P 2 2 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ B : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ (μ : Measure ℝ) (Z : ℝ → GasMatrix) (q φ : ℝ → ℝ) (y p v S c : ℝ),
    Z y = gasMatrix γ p v S → c = -acousticC γ p S → |c| ≤ B →
    ‖Z y-P‖ ≤ r → (∀ᵐ x ∂μ, ‖Z x-P‖ ≤ r) → AEStronglyMeasurable Z μ →
    Integrable q μ → (∀ᵐ x ∂μ, 0 ≤ q x) →
    AEStronglyMeasurable φ μ → (∀ᵐ x ∂μ, |φ x| ≤ 1) →
    let F := fun x => (q x * φ x) • frozenTerm γ (Z x) (gasGenerator γ (-1) 0 (-1)) c
    Integrable F μ ∧ Integrable (fun x => q x * ‖Z x-Z y‖) μ ∧
      (∫ x, ‖F x‖ ∂μ) ≤ C * ∫ x, q x * ‖Z x-Z y‖ ∂μ ∧
      ‖∫ x, F x ∂μ‖ ≤ C * ∫ x, q x * ‖Z x-Z y‖ ∂μ := by
  obtain ⟨r,hr,h⟩ := frozenTerm_lip hg hh hs
  refine ⟨r,hr,fun B => ?_⟩
  let R := gasGenerator γ (-1) 0 (-1)
  obtain ⟨C,hC,hL⟩ := h (max B ‖R‖)
  refine ⟨C,hC,?_⟩
  intro μ Z q φ y p v S c hy hc hb hy' hz hm hi hn hφ hφ' F
  have hzero : frozenTerm γ (Z y) R c = 0 := by
    rw [hy,hc]
    exact ordinary_d_flux_zero hg p v S
  have hR : ‖R‖ ≤ max B ‖R‖ := le_max_right _ _
  have hcb := hb.trans (le_max_left B ‖R‖)
  have hD : Integrable (fun x => q x * ‖Z x-Z y‖) μ := by
    refine (hi.mul_const (r+r)).mono'
      (hi.aestronglyMeasurable.mul (hm.sub aestronglyMeasurable_const).norm) ?_
    filter_upwards [hz,hn] with x hx hq
    rw [Real.norm_of_nonneg (mul_nonneg hq (norm_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ hq
    exact (norm_sub_le_norm_sub_add_norm_sub _ P _).trans
      (add_le_add hx (by rw [norm_sub_rev]; exact hy'))
  have hmeas : AEStronglyMeasurable F μ := by
    let _ : MeasurableSpace GasMatrix := borel GasMatrix
    let _ : BorelSpace GasMatrix := ⟨rfl⟩
    let G := fun M => flux γ (stateMatrixInverse γ M) + c • stateMatrixInverse γ M
    have hd : AEStronglyMeasurable (fun x => fderiv ℝ G (Z x)) μ :=
      ((measurable_fderiv ℝ G).comp_aemeasurable hm.aemeasurable).aestronglyMeasurable
    have happ : Continuous (fun u : (GasMatrix →L[ℝ] State) × GasMatrix => u.1 u.2) :=
      continuous_fst.clm_apply continuous_snd
    exact (hi.aestronglyMeasurable.mul hφ).smul (happ.comp_aestronglyMeasurable
      (hd.prodMk (hm.mul (aestronglyMeasurable_const (b := R)))))
  have hbound : ∀ᵐ x ∂μ, ‖F x‖ ≤ C * (q x * ‖Z x-Z y‖) := by
    filter_upwards [hz,hn,hφ'] with x hx hq hf
    have hl := hL (Z x) (Z y) R R c c hx hy' hR hR hcb hcb
    simp only [hzero,sub_zero,sub_self,norm_zero,abs_zero,add_zero] at hl
    unfold F
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hq]
    exact (mul_le_mul (mul_le_of_le_one_right hq hf) hl (norm_nonneg _) hq).trans_eq (by ring)
  have hF := (hD.const_mul C).mono' hmeas hbound
  have hu := integral_mono_ae hF.norm (hD.const_mul C) hbound
  rw [integral_const_mul] at hu
  exact ⟨hF,hD,hu,(norm_integral_le_integral_norm F).trans hu⟩

/-- Sum the actual ordinary d terms on a trial slice. Speeds and
generators are those of the labels, with no mass-dependent correction. -/
theorem trial_ordinary_freeze (hg : 1 < γ) (p : State) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ {ι : Type} [Fintype ι] {H V J : ℝ} {U : Path} {A : ℝ → GasMatrix}
      {q : ℝ → ι → ℝ → ℝ} {c : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix},
    TrialSystem γ H V J p U A q c R →
    ∀ t ∈ Icc 0 H, ∀ (I : Finset ι) (Y : ι → ℝ) (S : Set ℝ) (φ : ℝ → ℝ),
    (∀ i ∈ I, R t i = gasGenerator γ (-1) 0 (-1) ∧
      c t i = -acousticC γ (log (pressure γ (U t (Y i)))) (entropy γ (U t (Y i)))) →
    AEStronglyMeasurable φ (volume.restrict S) → (∀ x, |φ x| ≤ 1) →
    let Z := fun x => stateMatrix γ (U t x)
    (∀ x, ‖Z x-stateMatrix γ p‖ ≤ r) →
    ‖∫ x in S, ∑ i ∈ I, (q t i x * φ x) • frozenTerm γ (Z x) (R t i) (c t i)‖ ≤
      C * ∑ i ∈ I, ∫ x in S, q t i x * ‖Z x-Z (Y i)‖ := by
  have hh : stateMatrix γ p 0 0 ≠ 0 := (exp_pos _).ne'
  have hs : stateMatrix γ p 2 2 ≠ 0 := (exp_pos _).ne'
  obtain ⟨r,hr,h⟩ := ordinary_freeze hg hh hs
  obtain ⟨C,hC,hf⟩ := h 2
  refine ⟨r,C,hr,hC,?_⟩
  intro ι inst H V J U A q c R sys t ht I Y S φ hl hφ hφ' Z hz
  have hc : Continuous Z := continuous_iff_continuousAt.mpr fun x =>
    (sys.spatial t ht x).continuousAt
  let F := fun i x => (q t i x * φ x) • frozenTerm γ (Z x) (R t i) (c t i)
  have hi (i : ι) (hI : i ∈ I) : IntegrableOn (F i) S ∧
      ‖∫ x in S, F i x‖ ≤ C * ∫ x in S, q t i x * ‖Z x-Z (Y i)‖ := by
    have hq := sys.density t ht i
    have hb := hf (volume.restrict S) Z (q t i) φ (Y i) (log (pressure γ (U t (Y i))))
      (U t (Y i) 1) (entropy γ (U t (Y i))) (c t i) rfl (hl i hI).2 (sys.speed t ht i)
      (hz _) (Eventually.of_forall hz) hc.aestronglyMeasurable hq.2.2.integrableOn
      (Eventually.of_forall hq.2.1) hφ (Eventually.of_forall hφ')
    unfold F
    rw [(hl i hI).1]
    exact ⟨hb.1,hb.2.2.2⟩
  change ‖∫ x in S, ∑ i ∈ I, F i x‖ ≤ _
  rw [integral_finsetSum _ (fun i hI => (hi i hI).1), Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hI => (hi i hI).2)

end Glass

