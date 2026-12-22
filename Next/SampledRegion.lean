import Next.SampledBall

/-! §§8.1,8.4. A closed admissible region can constrain different
coordinates separately. Retract both the sampled and current states.
A strict estimate on original solution prefixes removes both retractions. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical NNReal Topology
namespace Glass

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : ℝ} {N : ℕ} {D : Set E} {χ : E → E}
  {f : LaunchBatch H N → P → E → ℝ → E → E}

def InwardRegion (f : LaunchBatch H N → P → E → ℝ → E → E)
    (x : P → E) (D : Set E) : Prop :=
  ∀ p t, t ∈ Icc 0 H → ∀ u : ℝ → E, u 0 = x p →
    AbsolutelyContinuousOnInterval u 0 t →
    (∀ s ∈ Icc 0 t, u s ∈ D) → PrefixSteps f p u t → u t ∈ interior D

theorem prefixSteps_retract {p : P} {u : ℝ → E} {t : ℝ}
    (hw : 0 < meshWidth 0 N) (he : EqOn χ id D) (hs : ∀ s ∈ Icc 0 t, u s ∈ D) :
    PrefixSteps (fun j q y s v => f j q (χ y) s (χ v)) p u t ↔ PrefixSteps f p u t := by
  unfold PrefixSteps
  apply forall_congr'
  intro j
  apply eventually_congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s h
  have h₁ : launchTime j ∈ Icc 0 t :=
    ⟨(launchTime_mem hw j).1,h.1.trans (h.2.trans (min_le_left _ _))⟩
  have h₂ : s ∈ Icc 0 t := ⟨h₁.1.trans h.1,h.2.trans (min_le_left _ _)⟩
  rw [he (hs _ h₁),he (hs _ h₂)]
  rfl

theorem InwardRegion.stay {x : P → E} {p : P} {u : ℝ → E}
    (h : InwardRegion f x D) (hD : IsClosed D)
    (hH : 0 ≤ H) (hw : 0 < meshWidth 0 N) (he : EqOn χ id D) (hi : x p ∈ interior D)
    (h₀ : u 0 = x p) (ha : AbsolutelyContinuousOnInterval u 0 H)
    (hd : (∀ j, OnStep f j p u) ∨ (∀ j, OnStep (fun i q y s v => f i q (χ y) s (χ v)) j p u)) :
    (∀ t ∈ Icc 0 H, u t ∈ interior D) ∧ (∀ j, OnStep f j p u) ∧
      (∀ j, OnStep (fun i q y s v => f i q (χ y) s (χ v)) j p u) := by
  have hc := ha.continuousOn
  rw [uIcc_of_le hH] at hc
  have hp (t) (hs : ∀ s ∈ Icc 0 t, u s ∈ D) : PrefixSteps f p u t :=
    hd.elim (fun hv => onStep_prefix hv)
      (fun hv => (prefixSteps_retract hw he hs).mp (onStep_prefix hv))
  have hstep (t) (ht : t ∈ Icc 0 H) (hs : ∀ s ∈ Icc 0 t, u s ∈ D) :
      u t ∈ interior D := by
    have hu : uIcc 0 t ⊆ uIcc 0 H := by
      rw [uIcc_of_le ht.1,uIcc_of_le hH]
      exact Icc_subset_Icc_right ht.2
    exact h p t ht u h₀ (ha.mono hu) hs (hp t hs)
  have hclosed : IsClosed ((u ⁻¹' D) ∩ Icc 0 H) := by
    rw [inter_comm]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc hD
  have hsub : Icc 0 H ⊆ u ⁻¹' D := by
    have hstart : u 0 ∈ D := h₀.symm ▸ interior_subset hi
    apply hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hstart
    intro t ht hpre
    have ht' := Ico_subset_Icc_self ht
    have hmem := hstep t ht' (fun _ hs => hpre hs)
    have hlim : 𝓝[>] t ≤ 𝓝[Icc 0 H] t :=
      (nhdsWithin_mono _ Ioi_subset_Ici_self).trans
        (nhdsWithin_le_of_mem (Icc_mem_nhdsGE_of_mem ht))
    exact ((hc t ht').tendsto.mono_left hlim) (mem_interior_iff_mem_nhds.mp hmem)
  have hu := hp H (fun _ ht => hsub ht)
  exact ⟨fun t ht => hstep t ht fun _ hs => hsub (Icc_subset_Icc_right ht.2 hs),
    prefixSteps_end hw hu,
    prefixSteps_end hw ((prefixSteps_retract hw he (fun _ ht => hsub ht)).mpr hu)⟩

variable [CompleteSpace E] [TopologicalSpace P] [FirstCountableTopology P] [CompactSpace P]
  {K A : ℝ≥0} {H₀ : ℝ → ℝ} {L : ℕ} {κ : Type} {S : Finset κ} {Z : P → Fin L → ℝ}

theorem sampled_region (T : LaunchTable H N S)
    (hc : IsCutProfile H₀) (hH : 0 ≤ H) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (hr : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (hz : Continuous Z) {Y : E → Fin (Fintype.card S) → ℝ} (hy : Continuous Y)
    {F : LaunchBatch H N → CutPattern L → P → LaunchWeights N κ → ℝ → E → E}
    (hD : IsClosed D) (hχ : LipschitzWith A χ) (hm : ∀ q, χ q ∈ D) (he : EqOn χ id D)
    (hl : ∀ j C p, ∀ y ∈ D, ∀ s,
      (p,s) ∈ activeRegion H₀ (meshWidth 0 N) (launchTime j) (launchEnd j) Z C →
      LipschitzOnWith K (F j C p (fun i => T.weights H₀ hw j i (Y y)) s) D)
    (hf : ∀ j C x, x ∈ D → ContinuousOn
      (fun q : (P × ℝ) × LaunchWeights N κ => F j C q.1.1 q.2 q.1.2 x)
      {q | q.1 ∈ activeRegion H₀ (meshWidth 0 N) (launchTime j) (launchEnd j) Z C ∧
        ∃ y ∈ D, q.2 = fun i => T.weights H₀ hw j i (Y y)})
    {x : P → E} (hx : Continuous x) (hi : ∀ p, x p ∈ interior D)
    (hin : InwardRegion (sampledField T H₀ hw Z Y F) x D) :
    ∃ u : P → ℝ → E, (∀ p, u p 0 = x p) ∧
      ContinuousOn (Function.uncurry u) (univ ×ˢ Icc 0 H) ∧
      (∀ p, ∃ M, LipschitzOnWith M (u p) (Icc 0 H)) ∧
      (∀ p t, t ∈ Icc 0 H → u p t ∈ interior D) ∧
      (∀ j p, OnStep (sampledField T H₀ hw Z Y F) j p (u p)) ∧
      ∀ p (v : ℝ → E), v 0 = x p → AbsolutelyContinuousOnInterval v 0 H →
        (∀ j, OnStep (sampledField T H₀ hw Z Y F) j p v) → EqOn (u p) v (Icc 0 H) := by
  let g := fun j p y s v => sampledField T H₀ hw Z Y F j p (χ y) s (χ v)
  have hLip (j C p y s) (hs : (p,s) ∈ activeRegion H₀ (meshWidth 0 N)
      (launchTime j) (launchEnd j) Z C) :
      LipschitzWith (K*A)
        (fun v => F j C p (fun i => T.weights H₀ hw j i (Y (χ y))) s (χ v)) :=
    lipschitzOnWith_univ.mp
      ((hl j C p _ (hm y) s hs).comp hχ.lipschitzOnWith (fun r _ => hm r))
  have aux : ∃ u : P → ℝ → E, (∀ p, u p 0 = x p) ∧
      ContinuousOn (Function.uncurry u) (univ ×ˢ Icc 0 H) ∧
      (∀ p, ∃ M, LipschitzOnWith M (u p) (Icc 0 H)) ∧
      ∀ j p, OnStep g j p (u p) := by
    refine launch_steps hH hw.1 ?_ hx
    intro j y hy'
    let W := fun (p : P) i => T.weights H₀ hw j i (Y (χ (y p)))
    have hW : Continuous W := continuous_pi fun i =>
      (T.continuous_weights hc hw hr j i).comp (hy.comp (hχ.continuous.comp hy'))
    let G := fun C p s (v : E) => F j C p (W p) s (χ v)
    have hG (C) (v : E) : ContinuousOn (fun q : P × ℝ => G C q.1 q.2 v)
        (activeRegion H₀ (meshWidth 0 N) (launchTime j) (launchEnd j) Z C) := by
      apply (hf j C _ (hm v)).comp (f := fun q : P × ℝ => (q,W q.1))
      · exact (continuous_id.prodMk (hW.comp continuous_fst)).continuousOn
      · exact fun q hq => ⟨hq,_,hm (y q.1),rfl⟩
    have ht := (launchEnd_spec hw.1 j).2
    have hmov := active_moving hc hw.1 (launchTime_mem hw.1 j).1 ht.2 hz
      (F := G) (K := K*A) (fun C p => hLip j C p (y p)) hG
    obtain ⟨u,h₀,hcont,hL,hd⟩ := moving_lip ht.1.le hmov hy'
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
  have hu (p) := hin.stay hD hH hw.1 he (hi p) (h₀ p) (ha p) (.inr (fun j => hd j p))
  refine ⟨u,h₀,hcont,hL,fun p => (hu p).1,fun j p => (hu p).2.1 j,?_⟩
  intro p v hv hb hd'
  have hv' := hin.stay hD hH hw.1 he (hi p) hv hb (.inl hd')
  apply launch_steps_unique (K := K*A) hH hw.1 (fun j => hd j p) hv'.2.2
    (ha p) hb _ ((h₀ p).trans hv.symm)
  intro j
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact hLip j (pattern H₀ (meshWidth 0 N) (Z p) s) p (u p (launchTime j)) s
    (subset_closure ⟨hs,rfl⟩)

end Glass
