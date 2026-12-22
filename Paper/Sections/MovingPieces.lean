import Paper.Sections.PieceMeasurable
import Paper.Sections.TrialStability
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Sequences

/-! §8.4. Varying partitions. No identification of the event sets at
nearby parameters is needed. A common bound is imposed only at zero. -/
open Set Real MeasureTheory Filter
open scoped NNReal Topology
namespace Glass
variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace P] {a b : ℝ} {K : ℝ≥0}
  {F : P → ℝ → E → E} {D : P → Finset ℝ}

structure MovingPieces (D : P → Finset ℝ) (K : ℝ≥0) (a b : ℝ)
    (F : P → ℝ → E → E) : Prop where
  pieces : ∀ p, TrialPieces (D p) K a b (F p)
  zero : ∃ M : ℝ, ∀ p, ∀ᵐ s ∂volume.restrict (Icc a b), ‖F p s 0‖ ≤ M
  varies : ∀ {p : P} {q : ℕ → P}, Tendsto q atTop (𝓝 p) →
    ∀ᵐ s ∂volume.restrict (Icc a b), ∀ x, Tendsto (fun n => F (q n) s x) atTop (𝓝 (F p s x))

theorem MovingPieces.stability (hm : MovingPieces D K a b F) (hab : a ≤ b)
    {p : P} {q : ℕ → P} (hq : Tendsto q atTop (𝓝 p)) {U : ℕ → ℝ → E} {v : ℝ → E}
    (hu : ∀ n, AbsolutelyContinuousOnInterval (U n) a b)
    (hv : AbsolutelyContinuousOnInterval v a b)
    (hf : ∀ n, ∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt (U n) (F (q n) s (U n s)) s)
    (hg : ∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt v (F p s (v s)) s)
    (hi : Tendsto (fun n => U n a) atTop (𝓝 (v a))) :
    TendstoUniformlyOn U v atTop (Icc a b) := by
  obtain ⟨M,hM⟩ := hm.zero
  have hc := hv.continuousOn
  rw [uIcc_of_le hab] at hc
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hb (z : P) : ∀ᵐ s ∂volume.restrict (Icc a b),
      ‖F z s (v s)‖ ≤ K * B + M := by
    filter_upwards [(hm.pieces z).lipschitz_ae hab,hM z,
      ae_restrict_mem measurableSet_Icc] with s hl hsmall hs
    have hd := hl.dist_le_mul (v s) 0
    rw [dist_eq_norm,dist_zero_right] at hd
    exact (norm_le_norm_sub_add _ (F z s 0)).trans (add_le_add
      (hd.trans (mul_le_mul_of_nonneg_left (hB s hs) K.property)) hsmall)
  refine trial_stability (F := fun n => F (q n)) hu hv hf hg
    (fun n => (hm.pieces (q n)).lipschitz_ae hab) hi ?_
    (B := fun _ => (K*B+M) + (K*B+M)) (integrable_const _) ?_ ?_
  · intro n
    exact (((hm.pieces (q n)).aestronglyMeasurable hab hc).sub
      ((hm.pieces p).aestronglyMeasurable hab hc)).norm
  · intro n
    filter_upwards [hb (q n),hb p] with s h₁ h₂
    exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  · filter_upwards [hm.varies hq] with s hs
    exact hs (v s)

theorem moving_flow [CompleteSpace E] [FirstCountableTopology P]
    (hab : a ≤ b) (hm : MovingPieces D K a b F) {x : P → E} (hx : Continuous x) :
    ∃ u : P → ℝ → E, (∀ p, u p a = x p) ∧
      (∀ p, AbsolutelyContinuousOnInterval (u p) a b) ∧
      (∀ p, ∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt (u p) (F p s (u p s)) s) ∧
      ContinuousOn (Function.uncurry u) (univ ×ˢ Icc a b) ∧
      ∀ p (v : ℝ → E), v a = x p → AbsolutelyContinuousOnInterval v a b →
        (∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt v (F p s (v s)) s) →
        EqOn v (u p) (Icc a b) := by
  choose u h₀ hu hd using fun p => trial_pieces hab (hm.pieces p) (x p)
  refine ⟨u,h₀,hu,hd,?_,?_⟩
  · intro z hz
    apply tendsto_iff_seq_tendsto.mpr
    intro w hw
    obtain ⟨hw',hw''⟩ := tendsto_nhdsWithin_iff.mp hw
    have hq : Tendsto (fun n => (w n).1) atTop (𝓝 z.1) := (continuous_fst.tendsto z).comp hw'
    have hs : Tendsto (fun n => (w n).2) atTop (𝓝[Icc a b] z.2) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_snd.tendsto z).comp hw',hw''.mono fun _ h => h.2⟩
    have hi : Tendsto (fun n => u (w n).1 a) atTop (𝓝 (u z.1 a)) := by
      simp_rw [h₀]
      exact (hx.tendsto z.1).comp hq
    have hc := (hu z.1).continuousOn
    rw [uIcc_of_le hab] at hc
    exact (hm.stability hab hq (fun n => hu (w n).1) (hu z.1)
      (fun n => hd (w n).1) (hd z.1) hi).tendsto_comp (hc z.2 hz.2) hs
  · intro p v he hv hf t ht
    have hi : Tendsto (fun _ : ℕ => v a) atTop (𝓝 (u p a)) := by
      rw [he,h₀]
      exact tendsto_const_nhds
    have h := hm.stability (p := p) (q := fun _ => p) hab tendsto_const_nhds
      (fun _ => hv) (hu p) (fun _ => hf) (hd p) hi
    exact tendsto_nhds_unique tendsto_const_nhds (h.tendsto_at ht)

end Glass
