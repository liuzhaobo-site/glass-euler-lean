import Next.SliceFluxLip
import Next.CellSource
import Next.TrialInitial

/-! Control of the evolving mean on every prefix from the instantaneous
positive total alone, including prefixes ending at a switch. -/
noncomputable section
open Set MeasureTheory
open scoped Classical NNReal Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ r δ C w : ℝ} {φ H₀ : ℝ → ℝ} {L N : ℕ}
    {κ ν : Type} [Fintype κ] [Fintype ν]

variable {K D M B H c b : ℝ} {n : ℕ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

theorem SpeedRange.flux_size (h : SpeedRange γ r δ C K D) (hg : 1 < γ) :
    ∃ J : ℝ, 0 < J ∧ ∀ {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
      {H₀ φ : ℝ → ℝ} {w : ℝ}, IsCutProfile H₀ → IsLeafKernel φ → 0 < w →
      ∀ (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ)
      (a : ℝ) (P : CutPattern L) (t : ℝ) (v : SliceState L κ ν),
      positiveTotal v.2.1 ≤ δ →
      v.2.2 ∈ Metric.closedBall (stateMatrix γ (reference γ)) r →
      ‖sliceFlux γ H₀ φ w Z Y S τ a P t v‖ ≤ J * positiveTotal v.2.1 := by
  obtain ⟨A,hA,hΦ⟩ := slicePhi_bound hg
  let B := C * δ + r + ‖stateMatrix γ (reference γ)‖
  have hB : 0 < B := by
    have hδ := h.mass
    have hr := h.radius
    have hC := h.bound
    unfold B
    positivity
  refine ⟨B*A,by positivity,?_⟩
  intro L κ ν _ _ H₀ φ w hc hφ hw Z Y S τ a P t v hv hm
  obtain ⟨hF,hi,hf⟩ := hΦ h hc hφ hw Z Y S τ a P t v hv hm
  have hu := (h.estimates hc hφ hw Z Y S t v δ hv le_rfl hm).2.2.2
  unfold sliceFlux
  rw [norm_neg,mul_assoc]
  refine mean_flux_bound hB.le
    (continuous_iff_continuousAt.mpr fun x => (hu.slice.1 x).continuousAt) hF ?_ hi hf
  intro x
  exact (norm_le_norm_sub_add _ (stateMatrix γ (reference γ))).trans
    (add_le_add (h.matrix_near hc hφ hw Z Y S t v hv le_rfl hm x) le_rfl)

theorem SpeedRange.prefix_mean (h : SpeedRange γ r δ C K D) (hg : 1 < γ) :
    ∃ J : ℝ, 0 < J ∧ ∀ {H c b B M : ℝ} {N n : ℕ} {σ : Order H N n}
      {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {H₀ φ : ℝ → ℝ},
      IsCutProfile H₀ → IsLeafKernel φ → B ≤ δ →
      ∀ {G : CellField c b σ} {p : Branch c b σ} {t : ℝ} {u : ℝ → EState H N n},
      t ∈ Icc 0 H → u 0 = initialState γ σ p → AbsolutelyContinuousOnInterval u 0 t →
      (∀ s ∈ Icc 0 t, u s ∈ massRegion γ M B r H N n) →
      PrefixSteps (sampled H₀ hw (centreField γ H₀ φ (cellSource γ H₀ φ G))) p u t →
      ‖(u t).2.2 - stateMatrix γ (reference γ)‖ ≤ J * B * t := by
  obtain ⟨J,hJ,hj⟩ := h.flux_size hg
  refine ⟨J,hJ,?_⟩
  intro H c b B M N n σ hw H₀ φ hc hφ hB G p t u ht h₀ ha hm hs
  let proj : EState H N n →L[ℝ] GasMatrix :=
    (ContinuousLinearMap.snd ℝ _ GasMatrix).comp (ContinuousLinearMap.snd ℝ _ _)
  have hac : AbsolutelyContinuousOnInterval (fun s => (u s).2.2) 0 t :=
    proj.lipschitzWith.comp_absolutelyContinuousOnInterval ha
  have hd : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      ‖deriv (fun a => (u a).2.2) s‖ ≤ J*B := by
    have he := (prefixSteps_iff hw.1 ht.2).mp hs
    rw [← restrict_Ioo_eq_restrict_Icc] at he ⊢
    filter_upwards [he,ae_restrict_mem measurableSet_Ioo] with s hder hst
    have hx := hm s ⟨hst.1.le,hst.2.le⟩
    have hmem : s ∈ Ico 0 H := ⟨hst.1.le,hst.2.trans_le ht.2⟩
    let j := (launchTime_step hw.1 hmem).choose
    let P := pattern H₀ (meshWidth 0 N) (leftStart σ p) s
    rw [(mean_hasDerivAt hder).deriv,actualRate,dite_eq_left hmem]
    exact (hj hc hφ hw.1 (leftStart σ p) (meshCenter N) (principalSet H N n)
      (TrialLabels.table H N n).time (launchTime j) P s (u s) (le_trans hx.2.1 hB) hx.2.2).trans
        (mul_le_mul_of_nonneg_left hx.2.1 hJ.le)
  have he := ac_drift ht.1 hac hd
  rw [h₀,sub_zero] at he
  exact he

end Glass.LeafTable
