import Paper.Sections.EntryRegion
import Paper.Sections.FirstEntry
import Paper.Sections.AcousticMotion

/-! §9.1. The region along a right-moving label is closed in time and
persists under later cuts. At generation zero the region is the whole strip. -/
noncomputable section
open Set
open scoped NNReal
namespace Glass

variable {σ : Type} [Fintype σ] [Nonempty σ] {L : ℕ}
    {D : σ → ℝ → ℝ} {H w : ℝ} {j : ℕ} {H₀ : ℝ → ℝ} {X : Fin L → ℝ → ℝ}

def waveInside (D : σ → ℝ → ℝ) (H : ℝ) (j : ℕ) (X : Fin L → ℝ → ℝ)
    (l : Fin L) (t : ℝ) : Prop :=
  j = 0 ∨ entryPsi D H t (X l t) ≤ 4/(2:ℝ)^j

theorem entryPsi_continuous_along {Y : ℝ → ℝ}
    (hD : ∀ i, ContinuousOn (D i) (Icc 0 H)) (hY : ContinuousOn Y (Icc 0 H)) :
    ContinuousOn (fun t => entryPsi D H t (Y t)) (Icc 0 H) := by
  refine (ContinuousOn.finset_inf'_apply
    (f := fun i t => (D i 0 - H/2)/32 + max (Y t - D i t) 0 / 16)
    Finset.univ_nonempty ?_).sub hY
  intro i _
  exact continuousOn_const.add (((hY.sub (hD i)).sup continuousOn_const).div_const _)

theorem wave_entry_system {K : σ → ℝ≥0} {A : Fin L → ℝ≥0}
    (hH : 0 ≤ H) (hc : IsCutProfile H₀) (hw : 0 < w)
    (hD : ∀ i, LipschitzOnWith (K i) (D i) (Icc 0 H))
    (hd : ∀ i, AcousticBand H 1 (D i))
    (hX : ∀ l, LipschitzOnWith (A l) (X l) (Icc 0 H))
    (ha : ∀ l, AcousticBand H (-1) (X l)) :
    EntrySystem H (groupWeight H₀ w (fun i => X i 0)) (waveInside D H j X) := by
  apply group_entry_system hH hc hw
  · intro l
    by_cases h : j = 0
    · simp only [waveInside,h,true_or,and_true]
      exact (isClosed_Icc : IsClosed (Icc (0:ℝ) H))
    simp only [waveInside,h,false_or]
    exact isClosed_Icc.isClosed_le (entryPsi_continuous_along
      (fun i => (hD i).continuousOn) (hX l).continuousOn) continuousOn_const
  · intro l s hs t ht hst hin
    exact hin.imp_right fun he =>
      ((entryPsi_acoustic (hX l) (ha l) hD hd).2.antitoneOn hs ht hst).trans he

/-- The test window in (9.2) is only needed for a positive generation.
At a nonzero summand every member of this group is already inside. -/
theorem wave_entered_of_cost {φ : ℝ → ℝ} {t y a b p' : ℝ} {i : σ} {l : Fin L}
    (hφ : IsLeafKernel φ) (hw : 0 < w) (hsmall : w ≤ (1/(2:ℝ)^j)/8)
    (hstart : D i 0 = dyadic H j y) (hd : j = 0 ∨ y-w ≤ D i t)
    (hn : a * b * |p'| * φ ((X l t-y)/w) ≠ 0)
    (hx : ∀ m, 0 < groupWeight H₀ w (fun i => X i 0) t l m → |X m t - X l t| ≤ w) :
    Entered (groupWeight H₀ w (fun i => X i 0)) (waveInside D H j X) l t := by
  intro m hm
  exact hd.imp_right fun h => entryPsi_cost hφ hw hsmall hstart h hn (hx m hm)

end Glass
