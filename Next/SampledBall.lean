import Next.SampledLocal

/-! §§8.1,8.4. It suffices to control tables sampled from the same ball
on which the current-state field is estimated. Restricting a trajectory
to a prefix also restricts every sample used on that prefix. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Classical NNReal
namespace Glass

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H R : ℝ} {z : E} {N : ℕ}

theorem prefixSteps_clip_sample
    {f : LaunchBatch H N → P → E → ℝ → E → E} {p : P} {u : ℝ → E} {t : ℝ}
    (hw : 0 < meshWidth 0 N) (hs : ∀ s ∈ Icc 0 t, u s ∈ closedBall z R) :
    PrefixSteps (fun j q y => f j q (clipState z R y)) p u t ↔ PrefixSteps f p u t := by
  unfold PrefixSteps
  apply forall_congr'
  intro j
  apply eventually_congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s h
  have ht : launchTime j ∈ Icc 0 t :=
    ⟨(launchTime_mem hw j).1,h.1.trans (h.2.trans (min_le_left _ _))⟩
  rw [clipState_eq (hs _ ht)]

variable [CompleteSpace E] [TopologicalSpace P] [FirstCountableTopology P] [CompactSpace P]
  {K : ℝ≥0} {H₀ : ℝ → ℝ} {L : ℕ} {κ : Type} {S : Finset κ} {Z : P → Fin L → ℝ}

theorem sampled_ball (T : LaunchTable H N S)
    (hc : IsCutProfile H₀) (hH : 0 ≤ H) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (hr : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (hz : Continuous Z) {Y : E → Fin (Fintype.card S) → ℝ} (hy : Continuous Y)
    {F : LaunchBatch H N → CutPattern L → P → LaunchWeights N κ → ℝ → E → E}
    (hR : 0 ≤ R)
    (hl : ∀ j C p, ∀ y ∈ closedBall z R, ∀ s,
      (p,s) ∈ activeRegion H₀ (meshWidth 0 N) (launchTime j) (launchEnd j) Z C →
      LipschitzOnWith K (F j C p (fun i => T.weights H₀ hw j i (Y y)) s) (closedBall z R))
    (hf : ∀ j C x, x ∈ closedBall z R → ContinuousOn
      (fun q : (P × ℝ) × LaunchWeights N κ => F j C q.1.1 q.2 q.1.2 x)
      {q | q.1 ∈ activeRegion H₀ (meshWidth 0 N) (launchTime j) (launchEnd j) Z C ∧
        ∃ y ∈ closedBall z R, q.2 = fun i => T.weights H₀ hw j i (Y y)})
    {x : P → E} (hx : Continuous x) (hi : ∀ p, x p ∈ ball z R)
    (hin : InwardSteps (sampledField T H₀ hw Z Y F) x z R) :
    ∃ u : P → ℝ → E, (∀ p, u p 0 = x p) ∧
      ContinuousOn (Function.uncurry u) (univ ×ˢ Icc 0 H) ∧
      (∀ p, ∃ M, LipschitzOnWith M (u p) (Icc 0 H)) ∧
      (∀ p t, t ∈ Icc 0 H → u p t ∈ ball z R) ∧
      (∀ j p, OnStep (sampledField T H₀ hw Z Y F) j p (u p)) ∧
      ∀ p (v : ℝ → E), v 0 = x p → AbsolutelyContinuousOnInterval v 0 H →
        (∀ j, OnStep (sampledField T H₀ hw Z Y F) j p v) → EqOn (u p) v (Icc 0 H) := by
  let f := sampledField T H₀ hw Z Y F
  let Y' := Y ∘ clipState z R
  have hy' : Continuous Y' := hy.comp (clipState_lipschitz z R).continuous
  have hin' : InwardSteps (sampledField T H₀ hw Z Y' F) x z R := by
    intro p t ht v hv ha hs hd
    exact hin p t ht v hv ha hs ((prefixSteps_clip_sample (f := f) hw.1 hs).mp hd)
  obtain ⟨u,h₀,hc',hL,hu,hd,huniq⟩ := sampled_local T hc hH hw hr hz hy' (F := F)
    (K := K) hR (fun j C p y => hl j C p _ (clipState_mem hR y))
    (fun j C q hq => (hf j C q hq).mono (by
      rintro ⟨⟨p,s⟩,W⟩ ⟨hs,y,he⟩
      exact ⟨hs,_,clipState_mem hR y,he⟩)) hx hi hin'
  refine ⟨u,h₀,hc',hL,hu,?_,?_⟩
  · intro j p
    have hs (s) (h : s ∈ Icc 0 H) := ball_subset_closedBall (hu p s h)
    exact prefixSteps_end hw.1 ((prefixSteps_clip_sample (f := f) hw.1 hs).mp
      (onStep_prefix (fun i => hd i p))) j
  · intro p v hv ha hd'
    have hv' := (hin.stay hH hw.1 (hi p) hv ha (.inl hd')).1
    have hs (s) (h : s ∈ Icc 0 H) := ball_subset_closedBall (hv' s h)
    apply huniq p v hv ha
    exact prefixSteps_end hw.1 ((prefixSteps_clip_sample (f := f) hw.1 hs).mpr
      (onStep_prefix hd'))

end Glass
