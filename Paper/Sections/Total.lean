import Paper.Sections.SpatialRate
import Paper.Sections.MeanTrace
import Paper.Sections.Exhaust
import Paper.Sections.Gain

/-! The integrated part of (3.5) and the three lower time bounds.
Fix the test function before shrinking the averaging length. -/
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
namespace Glass

theorem total_gain (γ : ℝ) (hg : 1 < γ) (p : State) (hp : Physical γ p) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ TotalGainBound γ p r C := by
  obtain ⟨r,hr,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((physical_open hg).mem_nhds hp)
  obtain ⟨R,C,D,hR,hC,hD,spatial⟩ := mean_entropy_spatial hg hp
  obtain ⟨B,hB,endpoint⟩ := mean_trace_error hg hK
  refine ⟨min R r,C,lt_min hR hr,hC,?_⟩
  intro L T ρ hL hT hρ hρr U hu hb
  have h₀ : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have h₁ : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
  have hv (t : ℝ) (ht : t ∈ Icc 0 T) : ∀ᵐ x ∂dx L, U t x ∈ closedBall p r := by
    filter_upwards [near_ae hρ.le (hb.2 t ht)] with x hx
    rw [mem_closedBall,dist_eq_norm]
    exact hx.trans (le_min_iff.mp hρr).2
  have hi (t : ℝ) (ht : t ∈ Icc 0 T) := entropy_integrable hg hu hb.1 ht
  apply remove_cutoff hL ((hi T h₁).sub (hi 0 h₀))
  intro ψ hψ hpc hps hψ1
  obtain ⟨d,hd,hdL,margin⟩ := cutoff_margin hL hpc hps
  obtain ⟨A,hA⟩ := hpc.deriv.exists_bound_of_continuous (hψ.continuous_deriv (by simp))
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  let E := fun h : ℝ => T * (A*D*h*ρ + C*ρ^3) + 2*B*h*ρ
  have hlim : Tendsto E (𝓝[>] 0) (𝓝 (C*T*ρ^3)) := by
    have hcont : Continuous E := by unfold E; fun_prop
    rw [show C*T*ρ^3 = E 0 by unfold E; ring]
    exact hcont.continuousWithinAt
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)]
    with h hh hd'
  have hh' : 0 < h := hh
  have hl : h < L := lt_trans hd' hdL
  have hs := margin h hh' (le_of_lt hd')
  have hm := spatial L T ρ h hT hρ (le_min_iff.mp hρr).1 hh' hl U hu hb ψ
    (hψ.of_le (by decide)) hs hψ1 A hA₀ hA
  have e (t : ℝ) (ht : t ∈ Icc 0 T) := abs_le.mp
    (endpoint L ρ h hρ (le_min_iff.mp hρr).2 hh' hl _ (hb.2 t ht) ψ hψ.continuous hs hψ1)
  have hmi (t : ℝ) (ht : t ∈ Icc 0 T) :=
    mean_trace_integrable hg hK hh' hl (hb.2 t ht).1 (hv t ht) hψ.continuous
  have hi' (t : ℝ) (ht : t ∈ Icc 0 T) :
      Integrable (fun x => ψ x * entropy γ (U t x)) (dx L) := by
    have hw : ∀ᵐ x ∂dx L, ‖ψ x‖ ≤ 1 := Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hψ1 x).1]
      exact (hψ1 x).2
    simpa only [mul_comm] using
      (hi t ht).mul_bdd hψ.continuous.aestronglyMeasurable hw
  simp only [Pi.sub_apply, mul_sub] at hm ⊢
  rw [integral_sub (hmi T h₁) (hmi 0 h₀)] at hm
  rw [integral_sub (hi' T h₁) (hi' 0 h₀)]
  unfold E
  linarith only [hm, (e T h₁).2, (e 0 h₀).1]

theorem lower_bounds {γ : ℝ} (hg : 1 < γ) {p : State} (hp : Physical γ p) :
    ∃ R a : ℝ, 0 < R ∧ 0 < a ∧
    ∀ L T ρ δ : ℝ, 0 < L → 0 < ρ → ρ ≤ R → 0 < δ → δ ≤ R →
    (T ∈ FreeTimes γ L p ρ δ → a * (L * (1 + δ/ρ^3)) ≤ T) ∧
    (∀ q, p ≠ q → T ∈ FixedTimes γ L p ρ δ q →
      a * (L * (1 + (entropy γ q - entropy γ p)/ρ^3)) ≤ T) ∧
    (∀ u v, Physical γ u → ‖u-p‖ ≤ R → u ≠ v → T ∈ PairTimes γ L p ρ u v →
      a * (L * (1 + (entropy γ v - entropy γ u)/ρ^3)) ≤ T) := by
  obtain ⟨_,_,hr,hC,hb⟩ := total_gain γ hg p hp
  exact lower_of_total hg hp hr hC hb

end Glass

