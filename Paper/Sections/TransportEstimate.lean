import Paper.Sections.TransportTrial

/-! §9.3. Uniform smallness for a family of finite trials. The constants
are chosen before any mesh or label set. -/
open Set MeasureTheory Filter Metric
open scoped Matrix.Norms.Operator Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

def TransportTrial (γ H V J A₀ η : ℝ) (p : State) (U : Path) : Prop :=
  StripMeasurable 1 H U ∧
  ∃ (ι : Type) (inst : Fintype ι) (A : ℝ → GasMatrix) (q : ℝ → ι → ℝ → ℝ)
    (c : ℝ → ι → ℝ) (R : ℝ → ι → GasMatrix),
    TrialSystem γ H V J p U A q c R ∧ TrialSigns γ c R H ∧
    (∀ᵐ x ∂dx 1, AbsolutelyContinuousOnInterval (fun t => trialZ γ U t x) 0 H) ∧
    IntegrableOn (fun z => ‖trialPhi q c R z.1 z.2‖) (strip 1 H) ∧
    IntegrableOn (fun z => ‖compatError (trialZ γ U) (trialPhi q c R) z.1 z.2‖) (strip 1 H) ∧
    TrialPairings γ H U q c R ∧
    (∫ z in strip 1 H, ‖compatError (trialZ γ U) (trialPhi q c R) z.1 z.2‖) ≤ A₀ * η ∧
    ∀ i : Fin 3, ∀ φ : Test, UnitTest 1 H φ →
      |∫ z in strip 1 H, trialTransport γ U q c R z i * φ z| ≤ A₀ * η

variable {γ H : ℝ} {p : State}

theorem trial_matrix_small (hg : 1 < γ) (hH : 0 ≤ H) (p : State) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V ∈ Icc (0:ℝ) δ, ∀ {J : ℝ}
    {ι : Type} [Fintype ι] {U : Path} {A : ℝ → GasMatrix} {q : ℝ → ι → ℝ → ℝ}
    {c : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix}, TrialSystem γ H V J p U A q c R →
    ∀ t ∈ Icc 0 H, ∀ x, ‖trialZ γ U t x - stateMatrix γ p‖ ≤ r := by
  obtain ⟨K,hK,hG⟩ := label_bounds hg
  let P := stateMatrix γ p
  let D := 16*H*‖P‖*K + 8*‖P‖*K
  have hf (a y : ℝ) (hy : 0 < y) : ∀ᶠ V in 𝓝 (0:ℝ), a*V < y :=
    (show Continuous (fun V : ℝ => a*V) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa))
  have hh : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨δ,hδ,hsmall⟩ := nhds_basis_closedBall.mem_iff.mp ((hf 2 _ hh).and
    ((hf (2*K) _ hh).and ((hf (8*H*K) _ hh).and (hf D _ hr))))
  refine ⟨δ,hδ,?_⟩
  intro V hv J ι inst U A q c R sys t ht x
  obtain ⟨hs,hk,hw,hr'⟩ := hsmall (show V ∈ closedBall (0:ℝ) δ by
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hv.1]
    exact hv.2)
  have hz := sys.drift hH hK hv.1 hs.le (fun N h => (hG N h).1) hk.le hw.le
  exact (((hz t ht).2.2 x).2.2.trans hr'.le)

theorem trial_estimate_of_transport (hg : 1 < γ) (hH : 0 ≤ H)
    (hp : Physical γ p) (J : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V ∈ Icc (0:ℝ) δ, ∀ A₀ : ℝ,
    ∃ M : ℝ, ∃ G : Test → ℝ, ∀ {ρ η : ℝ} {U : Path},
    0 < ρ → closedBall p ρ ⊆ {u | Physical γ u} → Budget 1 H p ρ U →
    0 ≤ η → TransportTrial γ H V J A₀ η p U → TrialEstimate γ H M η G U := by
  obtain ⟨r,hr,hs⟩ := strong_of_transport hg hH p
  obtain ⟨δ,hδ,hz⟩ := trial_matrix_small hg hH p hr
  obtain ⟨d,hd,hf⟩ := trial_estimate_of_strong hg hH hp J
  refine ⟨min δ d,by positivity,?_⟩
  intro V hv A₀
  obtain ⟨D,hD⟩ := hs J V A₀
  obtain ⟨M,G,hG⟩ := hf V ⟨hv.1,(le_min_iff.mp hv.2).2⟩ A₀ D
  refine ⟨M,G,?_⟩
  rintro ρ η U hρ hk hU hη ⟨hm,ι,inst,A,q,c,R,sys,ht,ha,hi,he,hp',herr,hw⟩
  refine hG η hη U (hD sys ht hρ hk hU hm ha ?_ hi he hp' herr hw)
    (bounded_state_integral hm (strip_ball hρ hm hU.2)
      (entropy_measurable γ) ((entropy_smooth hg).continuousOn.mono hk))
  exact ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    (fun z h => hz V ⟨hv.1,(le_min_iff.mp hv.2).1⟩ sys z.1 (Ioo_subset_Icc_self h.1) z.2)

end Glass
