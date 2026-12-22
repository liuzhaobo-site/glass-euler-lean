import Next.RarefactionDefect
import Paper.Sections.Charts

open Real Set
namespace Glass

private theorem smooth_three {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a b c : X → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hc : ContDiff ℝ 1 c) :
    ContDiff ℝ 1 (fun z => triple (a z) (b z) (c z)) := by
  apply (contDiff_piLp _).mpr
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

/-- A common bound for both acoustic directions on a compact set of
logarithmic pressure, velocity and entropy coordinates. -/
theorem characteristic_bound {γ : ℝ} (hg : 1 < γ) {E Q : State → ℝ}
    (h : EntropyPair γ E Q) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) :
    ∃ M : ℝ, 0 < M ∧ ∀ p ∈ K, ∀ ε : ℝ, ε^2 = 1 →
      |characteristicEntropy γ ε E p.1 p.2.1 p.2.2| ≤ M := by
  let U := fun z : (ℝ × ℝ × ℝ) × ℝ => gasState γ z.1.1 z.1.2.1 z.1.2.2
  let D := fun z : (ℝ × ℝ × ℝ) × ℝ =>
    gasTangent γ z.1.1 z.1.2.1 z.1.2.2 z.2 (exp z.1.1 / acousticC γ z.1.1 z.1.2.2) 0
  have hu : Continuous U := by
    have ht : ContDiff ℝ 1 (fun z : (ℝ × ℝ × ℝ) × ℝ =>
        triple (gasTau γ z.1.1 z.1.2.2) z.1.2.1 (exp z.1.1)) := by
      unfold gasTau
      simp only [div_eq_mul_inv]
      apply smooth_three <;> fun_prop
    exact (conserved_smooth γ).continuous.comp ht.continuous
  have hd : ContDiff ℝ 1 D := by
    simp only [D,gasTangent,pressure_div_c hg,gasTau,gasH,div_eq_mul_inv]
    apply smooth_three <;> fun_prop
  have he : Continuous (fun z => fderiv ℝ E (U z)) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hp : Physical γ (U z) := gasState_physical hg _ _ _
    exact ((h.1.contDiffAt ((physical_open hg).mem_nhds hp)).continuousAt_fderiv
      (by simp)).comp hu.continuousAt
  obtain ⟨B,hB⟩ := (hK.prod (isCompact_Icc (a := (-1:ℝ)) (b := 1))).exists_bound_of_continuousOn
    (he.clm_apply hd.continuous).continuousOn
  refine ⟨max 1 B,lt_max_of_lt_left one_pos,?_⟩
  intro p hp ε hε
  have hs : ε ∈ Icc (-1:ℝ) 1 := by
    constructor <;> nlinarith only [hε,sq_nonneg (ε+1),sq_nonneg (ε-1)]
  rw [← Real.norm_eq_abs]
  exact (hB (p,ε) ⟨hp,hs⟩).trans (le_max_right _ _)

end Glass
