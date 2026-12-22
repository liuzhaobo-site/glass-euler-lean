import PressureWindow12
import MeanPressureWindow12
import EnvelopeLimit12

/-! The local pressure bound in (3.10). The logarithm is compared to
pressure on one physical ball, uniformly on all smaller rectangles. -/
noncomputable section
open MeasureTheory Set Filter Metric
namespace Glass.EntropyLocal12

variable {γ : ℝ} {p : State}

theorem pressure_envelope (hg : 1 < γ) (hp : Physical γ p) :
    ∃ R C D : ℝ, 0 < R ∧ 0 < C ∧ 0 < D ∧ EnvelopeBound γ p R C D := by
  obtain ⟨r,hr,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((physical_open hg).mem_nhds hp)
  obtain ⟨M,hM⟩ := (isCompact_closedBall p r).exists_bound_of_continuousOn
    ((pressure_smooth γ).continuousOn.mono hK)
  have hM' (v : State) (hv : v ∈ closedBall p r) : pressure γ v ≤ M :=
    (le_abs_self _).trans (hM v hv)
  have hm : 0 < M := hp.2.trans_le (hM' p (mem_closedBall_self hr.le))
  obtain ⟨r',C,hr',hC,est⟩ := New12.pressure_residual_window hg hp
  refine ⟨min r r',2*C,3*C*M,by positivity,by positivity,by positivity,?_⟩
  intro L T ρ h J hT hρ hρr hh hl hJ U hu hb hP
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hρr
  obtain ⟨hi,hb'⟩ := joint_window hg hT hρ hu hb hh hl (mul_nonneg hm.le hJ)
    (fun k hk hkl => pressure_translate hu hb hρ h₁ hK hM' hP hk hkl)
  refine ⟨_,hi.const_mul (C*h⁻¹),?_,?_⟩
  · simp only [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hb' (show 0 ≤ C*h⁻¹ by positivity)).trans_eq ?_
    field_simp
  · intro t ht x hx
    exact est L ρ h hρ.le h₂ hh (U t) (hb.2 t (Ioo_subset_Icc_self ht)) x hx

theorem local_gain (hg : 1 < γ) (hp : Physical γ p) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ LocalGain γ p r C := by
  obtain ⟨_,_,_,hr,_,hD,bound⟩ := pressure_envelope hg hp
  exact gain_of_envelope hg hp hr hD bound

end Glass.EntropyLocal12
