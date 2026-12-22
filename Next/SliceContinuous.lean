import Next.SliceChange

/-! §§7.2, 8.4. Joint dependence of the spatial ODE on the initial
centres, time and current state, followed by evaluation on the full line. -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    {γ w : ℝ} {H₀ φ : ℝ → ℝ}

theorem sliceR_L1_continuous (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) (hw : 0 < w) (Y : ν → ℝ) (S : Finset κ) :
    let s := {q : (Fin L → ℝ) × ℝ × SliceState L κ ν | positiveTotal q.2.2.2.1 ≤ 1}
    let R := fun q : (Fin L → ℝ) × ℝ × SliceState L κ ν =>
      sliceR γ H₀ φ w q.1 Y S q.2.1 q.2.2
    ∀ p ∈ s, Tendsto (fun q => ∫ x, ‖R q x - R p x‖) (𝓝[s] p) (𝓝 0) := by
  intro s R p hp
  obtain ⟨K,_,hK⟩ := sliceR_change L κ ν hg hc hφ hw
  let F := fun q : (Fin L → ℝ) × ℝ × SliceState L κ ν =>
    sliceField γ H₀ w q.1 S q.2.1 q.2.2
  have hF : Continuous F := continuous_pi fun i => sliceField_continuous hg hc w S i
  have hv : Continuous (fun q : (Fin L → ℝ) × ℝ × SliceState L κ ν => q.2.2) :=
    continuous_snd.snd
  have hbound : Tendsto (fun q => K * (dist q.2.2 p.2.2 + dist (F q) (F p)))
      (𝓝[s] p) (𝓝 0) := by
    have h : Continuous (fun q => K * (dist q.2.2 p.2.2 + dist (F q) (F p))) :=
      continuous_const.mul ((hv.dist continuous_const).add (hF.dist continuous_const))
    simpa only [dist_self, add_zero, mul_zero] using
      (h.continuousWithinAt (x := p) (s := s)).tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
    ?_ hbound
  filter_upwards [eventually_mem_nhdsWithin] with q hq
  exact hK Y S q.1 p.1 q.2.1 p.2.1 q.2.2 p.2.2 hq hp

set_option maxHeartbeats 500000 in
theorem SliceRange.matrix_continuousOn {p₀ : Glass.State} {r δ C : ℝ}
    (h : SliceRange γ p₀ r δ C) (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) (hw : 0 < w) (Y : ν → ℝ) (S : Finset κ)
    {B : ℝ} (hB : B ≤ δ) :
    ContinuousOn (fun z : ((Fin L → ℝ) × ℝ × SliceState L κ ν) × ℝ =>
      stateMatrix γ (sliceProfile γ H₀ φ w z.1.1 Y S z.1.2.1 z.1.2.2 z.2))
      ({q : (Fin L → ℝ) × ℝ × SliceState L κ ν |
          positiveTotal q.2.2.2.1 ≤ B ∧ q.2.2.2.2 ∈ closedBall (stateMatrix γ p₀) r} ×ˢ univ) := by
  let s := {q : (Fin L → ℝ) × ℝ × SliceState L κ ν |
      positiveTotal q.2.2.2.1 ≤ B ∧ q.2.2.2.2 ∈ closedBall (stateMatrix γ p₀) r}
  have he (q : (Fin L → ℝ) × ℝ × SliceState L κ ν) (hq : q ∈ s) :=
    h.estimates hc hφ hw q.1 Y S q.2.1 q.2.2 B hq.1 hB hq.2
  have hs : s ⊆ {q : (Fin L → ℝ) × ℝ × SliceState L κ ν | positiveTotal q.2.2.2.1 ≤ 1} :=
    fun _ hq => hq.1.trans (hB.trans h.small)
  refine reconstructed_continuousOn (P := (Fin L → ℝ) × ℝ × SliceState L κ ν)
    (γ := γ) (s := s)
    (R := fun q => sliceR γ H₀ φ w q.1 Y S q.2.1 q.2.2)
    (A := fun q => toTri q.2.2.2.2) (D := fun _ => C * B)
    (u := fun q => sliceProfile γ H₀ φ w q.1 Y S q.2.1 q.2.2)
    (fun q hq => (he q hq).2.2.2) (fun q hq => (he q hq).1)
    (fun q hq => (he q hq).2.1) (fun q hq => (he q hq).2.2.1) ?_ ?_
  · have hA : Continuous (fun q : (Fin L → ℝ) × ℝ × SliceState L κ ν =>
        q.2.2.2.2) := continuous_snd.snd.snd.snd
    exact (continuous_toTri.comp hA).continuousOn
  · intro p hp
    have hL := sliceR_L1_continuous (L := L) hg hc hφ hw Y S p (hs hp)
    exact hL.mono_left (nhdsWithin_mono _ hs)

end Glass.LeafTable
