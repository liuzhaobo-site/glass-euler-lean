import Paper.Sections.EdgePersistence

/-! §8.3. A principal left d label needs room for its entire shape.
It suffices to verify the motion law down to a positive threshold. -/
noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace Glass
variable {ι κ : Type} [Fintype ι] [Fintype κ] {i j j₂ : SpeedBand}
    {H V γ σ r : ℝ} {L N : ℝ≥0} {Y W : ℝ → ℝ}

def TrialBand.before (F : TrialBand ι j H) {T : ℝ} (ht : T ∈ Icc 0 H) :
    TrialBand ι j T where
  X := F.X
  m := F.m
  φ := F.φ
  A := F.A
  lip l := (F.lip l).mono (Icc_subset_Icc_right ht.2)
  speed := F.speed_before ht
  cont l := (F.cont l).mono (Icc_subset_Icc_right ht.2)
  pos l t h := F.pos l t (Icc_subset_Icc_right ht.2 h)
  shape := F.shape
  compact := F.compact
  nonneg := F.nonneg
  prob := F.prob

theorem TrialBand.before_total (F : TrialBand ι j H) {T : ℝ} (ht : T ∈ Icc 0 H) :
    (F.before ht).total T ≤ F.total H := by
  change F.total T ≤ F.total H
  refine Finset.sum_le_sum fun l _ => ?_
  obtain ⟨s,hs,he,_⟩ := runningMass_attains (F.cont l) ht
  rw [he]
  exact (F.running (right_mem_Icc.mpr (ht.1.trans ht.2)) l).2 s (Icc_subset_Icc_right ht.2 hs)

/-- The maximum of minus the gap detects first contact with r.
At this time the entire prefix satisfies the threshold hypothesis. -/
theorem edge_threshold (F : TrialBand ι j H) (G : TrialBand κ j₂ H)
    (hg : 1 < γ) (hσ : σ = 1 ∨ σ = -1)
    (hij : i ≠ j) (hik : i ≠ j₂) (hH : 0 ≤ H) (hv : V ≤ 1/24)
    (hf : F.total H ≤ 2*V) (hg' : G.total H ≤ 2*V)
    (hy : LipschitzOnWith L Y (Icc 0 H)) (hw : LipschitzOnWith N W (Icc 0 H))
    (hs : InSpeedBand H i Y) (hr : 0 ≤ r) (h₀ : r < (W 0-Y 0)/2)
    (he : ∀ᵐ t ∂volume.restrict (Icc 0 H), r ≤ W t - Y t →
      ∃ v w : ℝ, HasDerivAt Y v t ∧ HasDerivAt W w t ∧ |v| ≤ 3/2 ∧ |w| ≤ 3/2 ∧
        EdgeEvolution γ σ V (Y t) (W t) v w (fun x =>
          bandDensity F.X F.m F.φ t x + bandDensity G.X G.m G.φ t x)) :
    ∀ t ∈ Icc 0 H, (W 0-Y 0)/2 ≤ W t-Y t := by
  have pre (T : ℝ) (ht : T ∈ Icc 0 H) (h : ∀ t ∈ Icc 0 T, r ≤ W t-Y t) :
      ∀ t ∈ Icc 0 T, (W 0-Y 0)/2 ≤ W t-Y t := by
    have sub : Icc (0:ℝ) T ⊆ Icc 0 H := Icc_subset_Icc_right ht.2
    refine edge_persistence (F.before ht) (G.before ht) hg hσ hij hik ht.1 hv
      ((F.before_total ht).trans hf) ((G.before_total ht).trans hg')
      (hy.mono sub) (hw.mono sub) (ae_restrict_of_ae_restrict_of_subset sub hs)
      (by linarith only [hr,h₀]) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub he,
      ae_restrict_mem measurableSet_Icc] with t het hmem _
    exact het (h t hmem)
  apply pre H (right_mem_Icc.mpr hH)
  intro t ht
  by_contra! hbad
  let f := fun u => Y u - W u
  have hc : ContinuousOn f (Icc 0 H) := hy.continuousOn.sub hw.continuousOn
  have hz : runningMass f 0 = Y 0 - W 0 := by simp [runningMass,f]
  obtain ⟨z,_,hz'',hmax⟩ := runningMass_attains hc ht
  have hit : -r ∈ Icc (runningMass f 0) (runningMass f t) := by
    rw [hz,hz'']
    have h := hmax t (right_mem_Icc.mpr ht.1)
    unfold f at h ⊢
    constructor <;> linarith only [h,hr,h₀,hbad]
  obtain ⟨b,hb,heq⟩ := intermediate_value_Icc ht.1
    ((runningMass_continuous hc).mono (Icc_subset_Icc_right ht.2)) hit
  have hb' := Icc_subset_Icc_right ht.2 hb
  obtain ⟨u,hu,hval,hm⟩ := runningMass_attains hc hb'
  rw [heq] at hval
  have hp : ∀ a ∈ Icc 0 b, r ≤ W a-Y a := by
    intro a ha
    have h := hm a ha
    unfold f at h hval
    linarith only [h,hval]
  unfold f at hval
  linarith only [pre b hb' hp u hu,h₀,hval]

end Glass

