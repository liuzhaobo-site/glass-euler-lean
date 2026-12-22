import Paper.Sections.CutEvolution
import Paper.Sections.LaunchStepsODE
import Paper.Sections.LaunchTableRows

/-! §§8.1, 8.4. Use the observed principal positions at the start of
each step. Thus the field samples the solution itself at every launch. -/
noncomputable section
open Set MeasureTheory Real Filter
open scoped Classical NNReal
namespace Glass
variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace P] [FirstCountableTopology P] {K : ℝ≥0}

theorem moving_lip {a b : ℝ} {D : P → Finset ℝ} {F : P → ℝ → E → E}
    (hab : a ≤ b) (hm : MovingPieces D K a b F) {x : P → E} (hx : Continuous x) :
    ∃ u : P → ℝ → E, (∀ p, u p a = x p) ∧
      ContinuousOn (Function.uncurry u) (univ ×ˢ Icc a b) ∧
      (∀ p, ∃ L, LipschitzOnWith L (u p) (Icc a b)) ∧
      ∀ p, ∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt (u p) (F p s (u p s)) s := by
  obtain ⟨u,h₀,_,hd,hc,hu⟩ := moving_flow hab hm hx
  refine ⟨u,h₀,hc,?_,hd⟩
  intro p
  obtain ⟨v,L,hv,hl,hf⟩ := trial_pieces_lipschitz hab (hm.pieces p) (x p)
  have ha : AbsolutelyContinuousOnInterval v a b := by
    rw [← uIcc_of_le hab] at hl
    exact hl.absolutelyContinuousOnInterval
  have he : EqOn v (u p) (Icc a b) := by
    apply hu p v hv ha
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae ((D p).finite_toSet.countable.ae_notMem volume)] with t ht ht'
    exact hf t ht ht'
  refine ⟨L,?_⟩
  intro s hs t ht
  rw [← he hs,← he ht]
  exact hl hs ht

variable {H : ℝ} {H₀ : ℝ → ℝ} {N L : ℕ} {κ : Type} {S : Finset κ}
    {Z : P → Fin L → ℝ}

abbrev LaunchWeights (N : ℕ) (κ : Type) := Fin (10*N) → κ → ℝ

def sampledField (T : LaunchTable H N S) (H₀ : ℝ → ℝ)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (Z : P → Fin L → ℝ) (Y : E → Fin (Fintype.card S) → ℝ)
    (F : LaunchBatch H N → CutPattern L → P → LaunchWeights N κ → ℝ → E → E)
    (j : LaunchBatch H N) (p : P) (z : E) (s : ℝ) :=
  F j (pattern H₀ (meshWidth 0 N) (Z p) s) p
    (fun u => T.weights H₀ hw j u (Y z)) s

theorem sampled_flow [CompactSpace P] [Fintype κ] (T : LaunchTable H N S)
    (hc : IsCutProfile H₀) (hH : 0 ≤ H) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (hr : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (hz : Continuous Z) {Y : E → Fin (Fintype.card S) → ℝ} (hy : Continuous Y)
    {F : LaunchBatch H N → CutPattern L → P → LaunchWeights N κ → ℝ → E → E}
    (hl : ∀ j C p (W : LaunchWeights N κ), (∀ i, FullSplit (W i)) →
      ∀ s ∈ Icc (launchTime j) (launchEnd j), LipschitzWith K (F j C p W s))
    (hf : ∀ j C x, ContinuousOn
      (fun z : (P × LaunchWeights N κ) × ℝ => F j C z.1.1 z.1.2 z.2 x)
      ({z | ∀ i, FullSplit (z.2 i)} ×ˢ Icc (launchTime j) (launchEnd j)))
    {x : P → E} (hx : Continuous x) :
    ∃ u : P → ℝ → E, (∀ p, u p 0 = x p) ∧
      ContinuousOn (Function.uncurry u) (univ ×ˢ Icc 0 H) ∧
      (∀ p, ∃ M, LipschitzOnWith M (u p) (Icc 0 H)) ∧
      ∀ j p, OnStep (sampledField T H₀ hw Z Y F) j p (u p) := by
  refine launch_steps hH hw.1 ?_ hx
  intro j y hy'
  let W := fun (p : P) i => T.weights H₀ hw j i (Y (y p))
  have hW : Continuous W := continuous_pi fun i =>
    (T.continuous_weights hc hw hr j i).comp (hy.comp hy')
  have hfull (p) (i) : FullSplit (W p i) := T.fullSplit hc hw hr j i _
  have ht := (launchEnd_spec hw.1 j).2
  let G := fun C p => F j C p (W p)
  have hc' (C) (z : E) : ContinuousOn (fun r : P × ℝ => G C r.1 r.2 z)
      (univ ×ˢ Icc (launchTime j) (launchEnd j)) := by
    apply (hf j C z).comp (f := fun r : P × ℝ => ((r.1,W r.1),r.2))
    · exact ((continuous_fst.prodMk (hW.comp continuous_fst)).prodMk continuous_snd).continuousOn
    · exact fun r hr' => ⟨hfull r.1,hr'.2⟩
  have hm := switched_moving hc hw.1 (launchTime_mem hw.1 j).1 ht.2 hz
    (F := G) (K := K) (fun C p => hl j C p _ (hfull p)) hc'
  obtain ⟨u,h₀,hcont,hL,hd⟩ := moving_lip ht.1.le hm hy'
  refine ⟨u,h₀,hcont,hL,?_⟩
  intro p
  unfold OnStep
  rw [h₀]
  exact hd p

end Glass
