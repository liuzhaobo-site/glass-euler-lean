import Next.SampledRiemann
import Paper.Sections.NearRep
import Paper.Sections.RelativeFlux

open Set Metric
open scoped NNReal ContDiff
namespace Glass

/-- Transfer both bounds through a scalar coordinate on the same physical ball. -/
theorem InitialScalar.of_lipschitz {p : State} {g : Profile} {ρ r K : ℝ}
    {F : State → ℝ} {C : ℝ≥0} (hr : 0 < ρ) (hle : ρ ≤ r)
    (hb : ∀ x, ‖g x - p‖ ≤ ρ) (hv : eVariationOn g (Ioo 0 1) ≤ ENNReal.ofReal (2*ρ))
    (hF : LipschitzOnWith C F (closedBall p r)) (hK : 2 * (C : ℝ) ≤ K) :
    InitialScalar (fun x => F (g x)) (F p) (K*ρ) := by
  have hm (x : ℝ) : g x ∈ closedBall p r := by
    rw [mem_closedBall,dist_eq_norm]
    exact (hb x).trans hle
  constructor
  · intro x _
    rw [← Real.norm_eq_abs]
    exact (hF.norm_sub_le (hm x) (mem_closedBall_self (hr.le.trans hle))).trans
      (mul_le_mul (by linarith only [C.coe_nonneg,hK]) (hb x) (norm_nonneg _) (by
        linarith only [C.coe_nonneg,hK]))
  · have h := hF.comp_eVariationOn_le
      (show MapsTo g (Ioo 0 1) (closedBall p r) from fun x _ => hm x)
    refine h.trans ((mul_le_mul_right hv _).trans ?_)
    rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul C.coe_nonneg,
      mul_left_comm (C : ℝ),← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK hr.le)

/-- One representative gives simultaneous scalar data for the initial
Riemann solver, with constants chosen before the size and the profile. -/
theorem initial_coordinates {γ : ℝ} {p : State} (hg : 1 < γ) (hp : Physical γ p) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ {ρ : ℝ} {f : Profile}, 0 < ρ → ρ ≤ ε → Near 1 p ρ f →
      ∃ g : Profile, SliceEq 1 f g ∧ (∀ x, Physical γ (g x) ∧ ‖g x-p‖ ≤ ρ) ∧
        eVariationOn g (Ioo 0 1) ≤ ENNReal.ofReal (2*ρ) ∧
        InitialScalar (fun x => Real.log (pressure γ (g x))) (Real.log (pressure γ p)) (K*ρ) ∧
        InitialScalar (fun x => g x 1) (p 1) (K*ρ) ∧
        InitialScalar (fun x => entropy γ (g x)) (entropy γ p) (K*ρ) := by
  obtain ⟨r,hr,hD⟩ := nhds_basis_closedBall.mem_iff.mp ((physical_open hg).mem_nhds hp)
  have hq : ContDiffOn ℝ ∞ (fun u => Real.log (pressure γ u)) {u | Physical γ u} :=
    (pressure_smooth γ).log (fun _ h => h.2.ne')
  obtain ⟨A,hA⟩ := (hq.mono hD).exists_lipschitzOnWith
    (by decide) (convex_closedBall p r) (isCompact_closedBall p r)
  obtain ⟨B,hB⟩ := ((entropy_smooth hg).mono hD).exists_lipschitzOnWith
    (by decide) (convex_closedBall p r) (isCompact_closedBall p r)
  let v : State →L[ℝ] ℝ := EuclideanSpace.proj 1
  let K : ℝ := 1 + 2 * (A + B + ‖v‖)
  refine ⟨r,K,hr,by unfold K; positivity,?_⟩
  intro ρ f hρ hle hf
  obtain ⟨g,hg',a,ha,har,hb,hv⟩ := near_rep hρ hρ hf
  have hb' (x : ℝ) := (hb x).trans har
  have hv' : eVariationOn g (Ioo 0 1) ≤ ENNReal.ofReal (2*ρ) :=
    hv.trans (ENNReal.ofReal_le_ofReal (by linarith only [ha]))
  refine ⟨g,hg',?_,hv',InitialScalar.of_lipschitz hρ hle hb' hv' hA ?_,
    InitialScalar.of_lipschitz hρ hle hb' hv' v.lipschitzWith.lipschitzOnWith ?_,
    InitialScalar.of_lipschitz hρ hle hb' hv' hB ?_⟩
  · intro x
    refine ⟨hD ?_,hb' x⟩
    rw [mem_closedBall,dist_eq_norm]
    exact (hb' x).trans hle
  all_goals
    simp only [K,coe_nnnorm]
    linarith only [A.coe_nonneg,B.coe_nonneg,norm_nonneg v]

end Glass
