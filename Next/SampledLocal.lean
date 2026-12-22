import Next.StepExit
import Next.ActiveRegion

/-! §§8.1,8.4. Local vector fields with endogenous sampled launch weights.
The data may have distinct one-sided limits at a switching event. -/
noncomputable section
open Set MeasureTheory Real Filter Metric
open scoped Classical NNReal
namespace Glass
variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace P] [FirstCountableTopology P] [CompactSpace P] {K : ℝ≥0}
  {H R : ℝ} {z : E} {H₀ : ℝ → ℝ} {N L : ℕ} {κ : Type} {S : Finset κ}
  {Z : P → Fin L → ℝ}

theorem sampled_local (T : LaunchTable H N S)
    (hc : IsCutProfile H₀) (hH : 0 ≤ H) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (hr : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (hz : Continuous Z) {Y : E → Fin (Fintype.card S) → ℝ} (hy : Continuous Y)
    {F : LaunchBatch H N → CutPattern L → P → LaunchWeights N κ → ℝ → E → E}
    (hR : 0 ≤ R)
    (hl : ∀ j C p (y : E) s,
      (p,s) ∈ activeRegion H₀ (meshWidth 0 N) (launchTime j) (launchEnd j) Z C →
      LipschitzOnWith K (F j C p (fun i => T.weights H₀ hw j i (Y y)) s) (closedBall z R))
    (hf : ∀ j C x, x ∈ closedBall z R → ContinuousOn
      (fun q : (P × ℝ) × LaunchWeights N κ => F j C q.1.1 q.2 q.1.2 x)
      {q | q.1 ∈ activeRegion H₀ (meshWidth 0 N) (launchTime j) (launchEnd j) Z C ∧
        ∃ y : E, q.2 = fun i => T.weights H₀ hw j i (Y y)})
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
  let g := stopCurrent f z R
  have aux : ∃ u : P → ℝ → E, (∀ p, u p 0 = x p) ∧
      ContinuousOn (Function.uncurry u) (univ ×ˢ Icc 0 H) ∧
      (∀ p, ∃ M, LipschitzOnWith M (u p) (Icc 0 H)) ∧
      ∀ j p, OnStep g j p (u p) := by
    refine launch_steps hH hw.1 ?_ hx
    intro j y hy'
    let W := fun (p : P) i => T.weights H₀ hw j i (Y (y p))
    have hW : Continuous W := continuous_pi fun i =>
      (T.continuous_weights hc hw hr j i).comp (hy.comp hy')
    have ht := (launchEnd_spec hw.1 j).2
    let G := fun C p s (r : E) => F j C p (W p) s (clipState z R r)
    have hc' (C) (r : E) : ContinuousOn (fun q : P × ℝ => G C q.1 q.2 r)
        (activeRegion H₀ (meshWidth 0 N) (launchTime j) (launchEnd j) Z C) := by
      apply (hf j C _ (clipState_mem hR r)).comp (f := fun q : P × ℝ => (q,W q.1))
      · exact (continuous_id.prodMk (hW.comp continuous_fst)).continuousOn
      · exact fun q hq => ⟨hq,y q.1,rfl⟩
    have hm := active_moving hc hw.1 (launchTime_mem hw.1 j).1 ht.2 hz
      (F := G) (K := K*2)
      (fun C p s hs => clip_field_lipschitz hR (hl j C p (y p) s hs)) hc'
    obtain ⟨u,h₀,hcont,hL,hd⟩ := moving_lip ht.1.le hm hy'
    refine ⟨u,h₀,hcont,hL,?_⟩
    intro p
    unfold OnStep
    rw [h₀]
    exact hd p
  obtain ⟨u,h₀,hcont,hL,hd⟩ := aux
  have ha (p) : AbsolutelyContinuousOnInterval (u p) 0 H := by
    obtain ⟨M,h⟩ := hL p
    rw [← uIcc_of_le hH] at h
    exact h.absolutelyContinuousOnInterval
  have hu (p) := hin.stay hH hw.1 (hi p) (h₀ p) (ha p) (.inr (fun j => hd j p))
  refine ⟨u,h₀,hcont,hL,fun p => (hu p).1,fun j p => (hu p).2.1 j,?_⟩
  intro p v hv hb hd'
  have hv' := hin.stay hH hw.1 (hi p) hv hb (.inl hd')
  apply launch_steps_unique (K := K*2) hH hw.1 (fun j => hd j p) hv'.2.2
    (ha p) hb _ ((h₀ p).trans hv.symm)
  intro j
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact clip_field_lipschitz hR
    (hl j (pattern H₀ (meshWidth 0 N) (Z p) s) p (u p (launchTime j)) s
      (subset_closure ⟨hs,rfl⟩))

end Glass
