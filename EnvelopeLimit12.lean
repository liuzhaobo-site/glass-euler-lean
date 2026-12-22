import EntropyEnvelope12
import Paper.Sections.Total

/-! First hold the cutoff fixed and let the window shrink.
The term from the cutoff derivative vanishes before exhaustion. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
namespace Glass.EntropyLocal12

def EnvelopeBound (γ : ℝ) (p : State) (R C D : ℝ) : Prop :=
  ∀ L T ρ h J : ℝ, 0 < T → 0 < ρ → ρ ≤ R → 0 < h → h < L → 0 ≤ J →
  ∀ U, Admissible γ L T U → Budget L T p ρ U → PressureTV γ L T U J →
    Envelope γ L T h U (h*(C*h*ρ^2+D*ρ*J))

theorem gain_of_envelope {γ R C D : ℝ} {p : State}
    (hg : 1 < γ) (hp : Physical γ p) (hR : 0 < R) (hD : 0 < D)
    (bound : EnvelopeBound γ p R C D) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ LocalGain γ p r K := by
  obtain ⟨r,hr,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((physical_open hg).mem_nhds hp)
  obtain ⟨S,M,hS,hM,spatial⟩ := weighted_envelope hg hp
  obtain ⟨B,hB,endpoint⟩ := mean_trace_error hg hK
  refine ⟨min (min R S) r,2*M*D,by positivity,by positivity,?_⟩
  intro L T ρ J hL hT hρ hρr hJ U hu hb hP
  obtain ⟨hρR,hρS⟩ := le_min_iff.mp (le_min_iff.mp hρr).1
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
  let E := fun h : ℝ => (A*M*h+2*M*ρ)*(C*h*ρ^2+D*ρ*J) + 2*B*h*ρ
  have hlim : Tendsto E (𝓝[>] 0) (𝓝 (2*M*D*ρ^2*J)) := by
    have hcont : Continuous E := by unfold E; fun_prop
    rw [show 2*M*D*ρ^2*J = E 0 by unfold E; ring]
    exact hcont.continuousWithinAt
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)]
    with h hh hd'
  have hh' : 0 < h := hh
  have hl : h < L := lt_trans hd' hdL
  have hs := margin h hh' (le_of_lt hd')
  have hF := bound L T ρ h J hT hρ hρR hh' hl hJ U hu hb hP
  have hm := spatial L T ρ h _ hT hρ hρS hh' hl U hu hb hF ψ
    (hψ.of_le (by decide)) hs hψ1 A hA₀ hA
  rw [show (A*M+M*(h⁻¹*(2*ρ)))*(h*(C*h*ρ^2+D*ρ*J)) =
    (A*M*h+2*M*ρ)*(C*h*ρ^2+D*ρ*J) by field_simp] at hm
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

end Glass.EntropyLocal12
