import LayerSigned12

/-! Positive half-sum of a distribution with its open-set variation. -/
noncomputable section
open Set MeasureTheory
namespace Glass.EntropyLocal12
variable {L T : ℝ} {F : Test → ℝ} {μ : Measure Plane} {φ : Test}

def upperHalf (F : Test → ℝ) (μ : Measure Plane) (φ : Test) :=
  ((∫ z, φ z ∂μ) + F φ)/2

theorem SignedBound.upper (h : SignedBound L T F μ) (hreg : μ.Regular) :
    ∃ ν : Measure Plane, ν ≤ μ ∧ PosTest L T (upperHalf F μ) ν := by
  have : IsFiniteMeasure μ := h.fin
  have : μ.Regular := hreg
  have ha : TestAdd L T (upperHalf F μ) := by
    intro φ ψ hp hq
    unfold upperHalf
    simp only [Pi.add_apply,integral_add
      (hp.1.continuous.integrable_of_hasCompactSupport hp.2.1)
      (hq.1.continuous.integrable_of_hasCompactSupport hq.2.1),h.add φ ψ hp hq]
    ring
  have hn (φ : Test) (hp : IsTest L T φ) (hφ : ∀ z, 0 ≤ φ z) : 0 ≤ upperHalf F μ φ := by
    unfold upperHalf
    linarith only [(abs_le.mp (h.sharp hp hφ)).1]
  have hm {s : Set Plane} (hs : IsOpen s) : mass L T (upperHalf F μ) s ≤ μ s := by
    refine iSup_le fun ψ => (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr ?_
    obtain ⟨φ,hφ⟩ := ψ
    change upperHalf F μ φ ≤ (μ s).toReal
    have hi := hφ.1.1.continuous.integrable_of_hasCompactSupport (μ := μ) hφ.1.2.1
    have he : (∫ z, φ z ∂μ) ≤ (μ s).toReal := by
      refine (integral_mono hi ((integrable_const _).indicator hs.measurableSet) ?_).trans_eq
        (integral_indicator_one (μ := μ) hs.measurableSet)
      intro z
      by_cases hz : z ∈ s
      · rw [indicator_of_mem hz]
        exact (le_abs_self _).trans (hφ.2.2 z)
      rw [indicator_of_notMem hz,image_eq_zero_of_notMem_tsupport (mt (@hφ.2.1 z) hz)]
    unfold upperHalf
    linarith only [he,(abs_le.mp (h.bound hs hφ)).2]
  have hf := ne_top_of_le_ne_top (measure_ne_top μ _) (hm isOpen_univ)
  refine ⟨(testContent ha hf).measure,?_,
    ⟨ha,hn,testContent_finite ha hf,fun _ hs => testContent_open ha hf hs⟩⟩
  intro s
  rw [s.measure_eq_iInf_isOpen μ]
  exact le_iInf fun u => le_iInf fun hsu => le_iInf fun hu =>
    (measure_mono hsu).trans ((testContent_open ha hf hu).trans_le (hm hu))

theorem VariationMeasure.signed {f : Test} {v : Plane}
    (hv : VariationMeasure L T f v μ) (hf : IntegrableOn f (Glass.strip L T)) :
    SignedBound L T (derivTest L T f v) μ := by
  refine ⟨derivTest_add hf v,hv.1,fun hs hp => ?_⟩
  rw [derivTest,abs_neg]
  exact hv.test hs hp

end Glass.EntropyLocal12

