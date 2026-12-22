import Paper.Sections.NearRep
import Paper.Sections.SliceLimit

/-! A local change of state coordinates preserves the sum of amplitude
and essential variation with a single Lipschitz factor. -/
open Set MeasureTheory Metric Filter
open scoped NNReal ENNReal Topology
namespace Glass

theorem near_map {L ρ : ℝ} {p : State} {f : Profile} {F : State → State} {C : ℝ≥0}
    (hr : 0 < ρ) (hf : Near L p ρ f)
    (hc : LipschitzOnWith C F (closedBall p ρ)) :
    Near L (F p) (C * ρ) (F ∘ f) := by
  have hε (ε : ℝ) (he : 0 < ε) : Near L (F p) (C * (ρ + ε)) (F ∘ f) := by
    obtain ⟨g,hfg,a,ha,har,hb,hv⟩ := near_rep hr he hf
    have hm (x : ℝ) : g x ∈ closedBall p ρ := by
      rw [mem_closedBall,dist_eq_norm]
      exact (hb x).trans har
    have heq : SliceEq L (F ∘ g) (F ∘ f) := by
      filter_upwards [hfg] with x hx using congrArg F hx.symm
    apply near_slice_eq _ heq
    refine near_limit (a := C * a) ⟨mul_nonneg C.coe_nonneg ha,
      mul_le_mul_of_nonneg_left (har.trans (le_add_of_nonneg_right he.le)) C.coe_nonneg⟩ ?_ ?_
    · intro x
      rw [Function.comp_apply, ← dist_eq_norm]
      have h := hc.dist_le_mul _ (hm x) _ (mem_closedBall_self hr.le)
      rw [dist_eq_norm (g x) p] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hb x) C.coe_nonneg)
    · have h := hc.comp_eVariationOn_le (show MapsTo g (Ioo 0 L) (closedBall p ρ) from
        fun x _ => hm x)
      rw [show (C : ℝ) * (ρ + ε) - C * a = C * (ρ - a + ε) by ring,
        ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      exact h.trans (mul_le_mul_right hv _)
  refine ⟨(hε 1 one_pos).1, ?_⟩
  have hl : Tendsto (fun ε : ℝ => (C : ℝ) * (ρ + ε)) (𝓝[>] 0) (𝓝 (C * ρ)) := by
    have hu : Continuous (fun ε : ℝ => (C : ℝ) * (ρ + ε)) := by fun_prop
    simpa only [add_zero] using (hu.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  apply ge_of_tendsto (ENNReal.tendsto_ofReal hl)
  filter_upwards [self_mem_nhdsWithin] with ε he using (hε ε he).2

end Glass
