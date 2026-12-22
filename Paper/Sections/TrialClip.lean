import Paper.Sections.ProjectionLip
import Paper.Sections.TrialParameters

/-! §8.4. Extend the field from a closed state ball and remove the extension
by a strict estimate on prefixes of solutions of the original equation. -/

open Set Metric Filter
open scoped NNReal Topology

namespace Glass

variable {a b R : ℝ}

/-- Continuous induction up to the first possible exit. The bound at the
right endpoint is included, without requiring a uniform inward margin. -/
theorem trial_stay {X : Type*} [PseudoMetricSpace X] {u : ℝ → X} {z : X}
    (hc : ContinuousOn u (Icc a b)) (ha : u a ∈ ball z R)
    (hb : ∀ s ∈ Icc a b, (∀ t ∈ Icc a s, u t ∈ closedBall z R) → u s ∈ ball z R) :
    ∀ t ∈ Icc a b, u t ∈ ball z R := by
  have hclosed : IsClosed ((u ⁻¹' closedBall z R) ∩ Icc a b) := by
    rw [inter_comm]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closedBall
  have hsub : Icc a b ⊆ u ⁻¹' closedBall z R := by
    apply hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset (ball_subset_closedBall ha)
    intro s hs hpre
    have hs' := Ico_subset_Icc_self hs
    have hmem := hb s hs' (fun _ ht => hpre ht)
    have hlim : 𝓝[>] s ≤ 𝓝[Icc a b] s :=
      (nhdsWithin_mono _ Ioi_subset_Ici_self).trans
        (nhdsWithin_le_of_mem (Icc_mem_nhdsGE_of_mem hs))
    exact ((hc s hs').tendsto.mono_left hlim)
      (mem_of_superset (isOpen_ball.mem_nhds hmem) ball_subset_closedBall)
  exact fun s hs => hb s hs fun _ ht => hsub (Icc_subset_Icc_right hs.2 ht)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {z : E} {K : ℝ≥0}

noncomputable def clipState (z : E) (R : ℝ) (x : E) : E :=
  z + clipBall R (x-z)

theorem clipState_mem (hR : 0 ≤ R) (x : E) : clipState z R x ∈ closedBall z R := by
  rw [clipState,mem_closedBall,dist_eq_norm,add_sub_cancel_left]
  simpa only [mem_closedBall,dist_zero_right] using clipBall_mem hR (x-z)

theorem clipState_eq {x : E} (hx : x ∈ closedBall z R) : clipState z R x = x := by
  rw [mem_closedBall,dist_eq_norm] at hx
  rw [clipState,clipBall_id hx,add_sub_cancel]

theorem clipState_lipschitz (z : E) (R : ℝ) : LipschitzWith 2 (clipState z R) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [clipState,clipState,dist_eq_norm,dist_eq_norm,add_sub_add_left_eq_sub]
  simpa only [sub_sub_sub_cancel_right,NNReal.coe_ofNat] using clipBall_point R (x-z) (y-z)

theorem clip_field_lipschitz {g : E → E} (hR : 0 ≤ R)
    (hg : LipschitzOnWith K g (closedBall z R)) :
    LipschitzWith (K * 2) (fun x => g (clipState z R x)) :=
  lipschitzOnWith_univ.mp
    (hg.comp (clipState_lipschitz z R).lipschitzOnWith fun x _ => clipState_mem hR x)

variable {P : Type*} [TopologicalSpace P] {f : P → ℝ → E → E}

theorem clip_field_continuous (hR : 0 ≤ R)
    (hc : ∀ x ∈ closedBall z R,
      ContinuousOn (fun q : P × ℝ => f q.1 q.2 x) (univ ×ˢ Icc a b)) (x : E) :
    ContinuousOn (fun q : P × ℝ => f q.1 q.2 (clipState z R x)) (univ ×ˢ Icc a b) :=
  hc _ (clipState_mem hR x)

/-- It suffices to estimate prefixes solving the original equation. -/
theorem trial_unclip {g : ℝ → E → E} {u : ℝ → E} (ha : u a ∈ ball z R)
    (hd : ∀ t ∈ Icc a b,
      HasDerivWithinAt u (g t (clipState z R (u t))) (Icc a b) t)
    (hb : ∀ s ∈ Icc a b, (∀ t ∈ Icc a s, u t ∈ closedBall z R) →
      (∀ t ∈ Icc a s, HasDerivWithinAt u (g t (u t)) (Icc a s) t) → u s ∈ ball z R) :
    (∀ t ∈ Icc a b, u t ∈ ball z R) ∧
    ∀ t ∈ Icc a b, HasDerivWithinAt u (g t (u t)) (Icc a b) t := by
  have hstay : ∀ t ∈ Icc a b, u t ∈ ball z R := by
    apply trial_stay (HasDerivWithinAt.continuousOn hd) ha
    intro s hs hpre
    refine hb s hs hpre fun t ht => ?_
    have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
    simpa only [clipState_eq (hpre t ht)] using (hd t (hsub ht)).mono hsub
  refine ⟨hstay,fun t ht => ?_⟩
  simpa only [clipState_eq (ball_subset_closedBall (hstay t ht))] using hd t ht

/-- The admissible initial states may depend on the frozen parameter.
The prefix hypothesis only concerns actual solutions inside the closed ball.
Uniqueness on the slab does not require a bound on the competing solution. -/
theorem trial_parameters_ball [CompleteSpace E] {S : Set (P × E)}
    (hab : a ≤ b) (hR : 0 < R)
    (hl : ∀ p t, t ∈ Icc a b → LipschitzOnWith K (f p t) (closedBall z R))
    (hc : ∀ x ∈ closedBall z R,
      ContinuousOn (fun q : P × ℝ => f q.1 q.2 x) (univ ×ˢ Icc a b))
    (hi : ∀ p x, (p,x) ∈ S → x ∈ ball z R)
    (hp : ∀ p x, (p,x) ∈ S → ∀ s ∈ Icc a b, ∀ u : ℝ → E, u a = x →
      (∀ t ∈ Icc a s, u t ∈ closedBall z R) →
      (∀ t ∈ Icc a s, HasDerivWithinAt u (f p t (u t)) (Icc a s) t) →
      u s ∈ ball z R) :
    ∃ Φ : P → E → ℝ → E,
      ContinuousOn (fun q : (P × E) × ℝ => Φ q.1.1 q.1.2 q.2) (S ×ˢ Icc a b) ∧
      ∀ p x, (p,x) ∈ S → Φ p x a = x ∧
        (∀ t ∈ Icc a b, Φ p x t ∈ ball z R) ∧
        (∀ t ∈ Icc a b,
          HasDerivWithinAt (Φ p x) (f p t (Φ p x t)) (Icc a b) t) ∧
        ∀ u : ℝ → E, u a = x →
          (∀ t ∈ Icc a b, HasDerivWithinAt u (f p t (u t)) (Icc a b) t) →
          EqOn u (Φ p x) (Icc a b) := by
  obtain ⟨Φ,hx,hd,hjoint,_,huniq⟩ :=
    trial_parameters (f := fun p t x => f p t (clipState z R x)) hab
      (fun p t ht => clip_field_lipschitz hR.le (hl p t ht)) (clip_field_continuous hR.le hc)
  refine ⟨Φ,hjoint.mono (fun _ h => ⟨mem_univ _,h.2⟩),?_⟩
  intro p x hpx
  obtain ⟨hin,heq⟩ := trial_unclip (g := f p)
    (by rw [hx]; exact hi p x hpx) (hd p x) (fun s hs => hp p x hpx s hs _ (hx p x))
  refine ⟨hx p x,hin,heq,?_⟩
  intro u hu hder
  have hstay : ∀ t ∈ Icc a b, u t ∈ ball z R := by
    apply trial_stay (HasDerivWithinAt.continuousOn hder) (hu.symm ▸ hi p x hpx)
    intro s hs hpre
    have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
    exact hp p x hpx s hs u hu hpre fun t ht => (hder t (hsub ht)).mono hsub
  apply huniq p x u hu
  intro t ht
  simpa only [clipState_eq (ball_subset_closedBall (hstay t ht))] using hder t ht

end Glass
