import Paper.Sections.SampledFlow
import Paper.Sections.TrialClip
import Paper.Sections.LaunchStepUnique

/-! §§8.1,8.4. Stop a field with sampled weights only in its current state.
Before exit the weights remain exactly those at the actual launch. -/
noncomputable section
open Set MeasureTheory Real Filter Metric
open scoped Classical NNReal
namespace Glass
variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H R : ℝ} {N : ℕ} {z : E} {K : ℝ≥0}
  {f : LaunchBatch H N → P → E → ℝ → E → E}

def PrefixSteps (f : LaunchBatch H N → P → E → ℝ → E → E)
    (p : P) (u : ℝ → E) (t : ℝ) : Prop :=
  ∀ j, ∀ᵐ s ∂volume.restrict (Icc (launchTime j) (min t (launchEnd j))),
    HasDerivAt u (f j p (u (launchTime j)) s (u s)) s

def stopCurrent (f : LaunchBatch H N → P → E → ℝ → E → E)
    (z : E) (R : ℝ) (j : LaunchBatch H N) (p : P) (y : E) (s : ℝ) (x : E) :=
  f j p y s (clipState z R x)

variable {p : P} {u : ℝ → E} {t : ℝ}

theorem onStep_prefix (h : ∀ j, OnStep f j p u) : PrefixSteps f p u t :=
  fun j => ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right (min_le_right _ _)) (h j)

theorem prefixSteps_end (hw : 0 < meshWidth 0 N)
    (h : PrefixSteps f p u H) : ∀ j, OnStep f j p u := by
  intro j
  unfold OnStep
  simpa only [min_eq_right (launchEnd_spec hw j).2.2] using h j

theorem prefixSteps_clip (hw : 0 < meshWidth 0 N)
    (hs : ∀ s ∈ Icc 0 t, u s ∈ closedBall z R) :
    PrefixSteps (stopCurrent f z R) p u t ↔ PrefixSteps f p u t := by
  unfold PrefixSteps stopCurrent
  apply forall_congr'
  intro j
  apply eventually_congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s h
  rw [clipState_eq (hs s ⟨(launchTime_mem hw j).1.trans h.1,h.2.trans (min_le_left _ _)⟩)]

def InwardSteps (f : LaunchBatch H N → P → E → ℝ → E → E)
    (x : P → E) (z : E) (R : ℝ) : Prop :=
  ∀ p t, t ∈ Icc 0 H → ∀ u : ℝ → E, u 0 = x p →
    AbsolutelyContinuousOnInterval u 0 t →
    (∀ s ∈ Icc 0 t, u s ∈ closedBall z R) → PrefixSteps f p u t → u t ∈ ball z R

theorem InwardSteps.stay {x : P → E} (h : InwardSteps f x z R)
    (hH : 0 ≤ H) (hw : 0 < meshWidth 0 N) (hx : x p ∈ ball z R)
    (he : u 0 = x p) (ha : AbsolutelyContinuousOnInterval u 0 H)
    (hd : (∀ j, OnStep f j p u) ∨ (∀ j, OnStep (stopCurrent f z R) j p u)) :
    (∀ t ∈ Icc 0 H, u t ∈ ball z R) ∧
      (∀ j, OnStep f j p u) ∧ (∀ j, OnStep (stopCurrent f z R) j p u) := by
  have hp (t : ℝ) (hs : ∀ s ∈ Icc 0 t, u s ∈ closedBall z R) : PrefixSteps f p u t :=
    hd.elim (fun hv => onStep_prefix hv)
      (fun hv => (prefixSteps_clip hw hs).mp (onStep_prefix hv))
  have hc := ha.continuousOn
  rw [uIcc_of_le hH] at hc
  have hi : ∀ t ∈ Icc 0 H, u t ∈ ball z R := by
    apply trial_stay hc (he.symm ▸ hx)
    intro t ht hs
    have hu : uIcc 0 t ⊆ uIcc 0 H := by
      rw [uIcc_of_le ht.1,uIcc_of_le hH]
      exact Icc_subset_Icc_right ht.2
    exact h p t ht u he (ha.mono hu) hs (hp t hs)
  have hcl (s) (hs : s ∈ Icc 0 H) := ball_subset_closedBall (hi s hs)
  exact ⟨hi,prefixSteps_end hw (hp H hcl),
    prefixSteps_end hw ((prefixSteps_clip hw hcl).mpr (hp H hcl))⟩

end Glass
