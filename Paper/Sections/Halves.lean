import Paper.Sections.Characteristics
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! §3.2. Two constant halves as a datum for the lower time bound. -/
open Real MeasureTheory Set
open scoped ENNReal ContDiff
namespace Glass

theorem twoPiece_near {L δ : ℝ} {p v : State} (_hL : 0 < L)
    (hd : 0 < δ) (hv : ‖v - p‖ ≤ δ / 2) :
    Near L p δ (fun x => if x < L / 2 then p else v) := by
  let F : Profile := fun x => if x < L / 2 then p else v
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have hi : Integrable F (dx L) :=
    Integrable.piecewise (s := Iio (L / 2)) measurableSet_Iio.nullMeasurableSet
      (integrable_const p).integrableOn (integrable_const v).integrableOn
  have he : eLpNorm (fun x => F x - p) ∞ (dx L) ≤ ENNReal.ofReal (δ / 2) := by
    have hm : AEStronglyMeasurable (fun x => F x - p) (dx L) :=
      hi.aestronglyMeasurable.sub aestronglyMeasurable_const
    rw [eLpNorm_exponent_top hm]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards with x
    unfold F
    split
    · simpa using (half_pos hd).le
    · exact hv
  let φ : ℝ → ℕ := fun x => if x < L / 2 then 0 else 1
  let g : ℕ → State := fun n => if n = 0 then p else v
  have hm : MonotoneOn φ (Ioo 0 L) := by
    intro x _ y _ hxy
    unfold φ
    split_ifs with hx hy hy
    · exact le_rfl
    · exact zero_le_one
    · exact (hx (hxy.trans_lt hy)).elim
    · exact le_rfl
  have hs : MapsTo φ (Ioo 0 L) {0, 1} := by
    intro x _
    unfold φ
    split <;> simp
  have ht : tv L F ≤ ENNReal.ofReal (δ / 2) := by
    refine (iInf_le (fun t : {t : Profile // SliceEq L F t} =>
      eVariationOn t.val (Ioo 0 L)) ⟨F, Filter.EventuallyEq.rfl⟩).trans ?_
    change eVariationOn F (Ioo 0 L) ≤ _
    have hF : F = g ∘ φ := by
      funext x
      simp only [F, g, Function.comp_apply, φ]
      split <;> simp
    rw [hF]
    refine (eVariationOn.comp_le_of_monotoneOn g φ hm hs).trans ?_
    rw [eVariationOn.pair]
    change edist p v ≤ _
    rw [edist_comm, edist_dist, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal hv
  refine ⟨hi, (add_le_add he ht).trans_eq ?_⟩
  rw [← ENNReal.ofReal_add (half_pos hd).le (half_pos hd).le, add_halves]

/-- The entropy increment is exactly proportional to δ. Both proportionality
and the permitted size of δ are selected before quantifying over L. -/
theorem half_datum {γ : ℝ} {p : State} (hg : 1 < γ) (hp : Physical γ p) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ L δ : ℝ, 0 < L → 0 < δ → δ ≤ d →
      ∃ v : State, Physical γ v ∧ ‖v - p‖ ≤ δ ∧ entropy γ v = entropy γ p + c * δ ∧
        pressure γ v = pressure γ p ∧ v 1 = p 1 ∧
        Near L p δ (fun x => if x < L / 2 then p else v) := by
  let F := fun s : ℝ => gasState γ (log (pressure γ p)) (p 1) (entropy γ p + s)
  have hF : ContDiff ℝ 1 F := by
    apply (contDiff_piLp _).mpr
    intro i
    fin_cases i
    all_goals
      simp [F, gasState, conserved, triple, gasTau]
      fun_prop
  have h0 : F 0 = p := by simpa [F] using gasState_surj hg hp
  have hl := hF.contDiffOn.locallyLipschitzOn (convex_Icc (0 : ℝ) 1)
  obtain ⟨M, hM⟩ := hl.exists_lipschitzOnWith_of_compact isCompact_Icc
  let c := 1 / (2 * ((M : ℝ) + 1))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, 1 / c, hc, by positivity, ?_⟩
  intro L δ hL hd hd'
  have hcd : c * δ ∈ Icc (0 : ℝ) 1 :=
    ⟨(mul_pos hc hd).le, (le_div_iff₀' hc).mp hd'⟩
  have hnorm : ‖F (c * δ) - p‖ ≤ δ / 2 := by
    calc
      ‖F (c * δ) - p‖ = ‖F (c * δ) - F 0‖ := by rw [h0]
      _ ≤ (M : ℝ) * ‖c * δ - 0‖ := hM.norm_sub_le hcd (left_mem_Icc.mpr zero_le_one)
      _ ≤ ((M : ℝ) + 1) * (c * δ) := by
        rw [sub_zero, Real.norm_of_nonneg hcd.1]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hcd.1
      _ = δ / 2 := by unfold c; field_simp
  refine ⟨F (c * δ), gasState_physical hg _ _ _, hnorm.trans (half_le_self hd.le),
    gasState_entropy hg _ _ _, ?_, rfl, twoPiece_near hL hd hnorm⟩
  unfold F
  rw [gasState_pressure hg, exp_log hp.2]

end Glass
