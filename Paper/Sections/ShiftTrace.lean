import Paper.Sections.AcousticMotion
import Paper.Sections.LeafShape

/-! §§8.4–8.5. In each trace, (u,z) is the point being traced and
(s,x) the incident crossing. Their time order depends on the family. -/
open Set Real
open scoped NNReal
namespace Glass

variable {X φ : ℝ → ℝ} {H w c t s u x y z : ℝ} {K : ℝ≥0}

private theorem shift_scales (hw : 0 < w) (hsmall : w ≤ 1/16) :
    4*w ≤ √w ∧ w^5 ≤ w := by
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_left hsmall hw.le]),
    pow_le_of_le_one hw.le (by linarith) (by decide)⟩

/-- The charge samples the stationary shape of radius 2w. A birth in the
same cell is within 3w, and the assigned compensator is to its left. -/
theorem charge_shift (hw : 0 < w) (hφ : IsLeafKernel φ)
    (hx : LipschitzOnWith K X (Icc 0 H)) (hv : AcousticBand H (-1) X)
    (hf : hitUpdate X t (c-2*√w) = X 0) (ht : t ∈ Icc 0 H) (hs : s ∈ Icc 0 H)
    (hstep : s ∈ Ico t (t+w)) (hcharge : leafShape φ (2*w) (x-c) ≠ 0)
    (hbirth : |y-c| ≤ w) :
    |x-y| ≤ 3*w ∧ 2*√w-7*w/2 ≤ x-X s ∧ x-X s ≤ 2*√w+7*w/2 := by
  have hc : |x-c| ≤ 2*w :=
    (lt_of_not_ge (fun h => hcharge (leafShape_zero hφ (by positivity) h))).le
  have ht' : s-t ∈ Ico 0 w := ⟨sub_nonneg.mpr hstep.1, by linarith [hstep.2]⟩
  have h := abs_le.mp (left_shift hx hv hf ht hs ht' hc)
  rw [abs_le] at hc hbirth ⊢
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

/-- Trace a compensator forward to a charging d wave. -/
theorem compensator_trace (hw : 0 < w) (hsmall : w ≤ 1/16) (hφ : IsLeafKernel φ)
    (hx : LipschitzOnWith K X (Icc 0 H)) (hv : AcousticBand H (-1) X)
    (hf : hitUpdate X t (c-2*√w) = X 0) (ht : t ∈ Icc 0 H) (hs : s ∈ Icc 0 H)
    (hstep : s ∈ Ico t (t+w)) (hcharge : leafShape φ (2*w) (x-c) ≠ 0)
    (hu : u ∈ Icc 0 H) (hus : u ≤ s) (hz : leafShape φ (w^5) (z-X u) ≠ 0) :
    z+u/2+√w/2 ≤ x+s/2 := by
  have h := (charge_shift hw hφ hx hv hf ht hs hstep hcharge
    (show |c-c| ≤ w by simpa using hw.le)).2.1
  have hz' : |z-X u| < w^5 :=
    lt_of_not_ge fun h => hz (leafShape_zero hφ (by positivity) h)
  obtain ⟨h₁,h₂⟩ := shift_scales hw hsmall
  linarith [(abs_lt.mp hz').2, (acoustic_secants hx hv hu hs hus).1]

/-- At the birth time the entire ordinary d support lies strictly to
the left of its source, within 3√w. -/
theorem ordinary_birth_shift (hw : 0 < w) (hsmall : w ≤ 1/16) (hφ : IsLeafKernel φ)
    (hx : LipschitzOnWith K X (Icc 0 H)) (hv : AcousticBand H 1 X)
    (ht : t ∈ Icc 0 H) (hs : s ∈ Icc 0 H) (hstep : s ∈ Ico t (t+w))
    (hlaunch : X t ∈ Icc (c-2*√w) (c-√w)) (hcell : |x-c| ≤ w/2)
    (hz : leafShape φ (w^5) (z-X s) ≠ 0) :
    √w/2 ≤ x-z ∧ x-z ≤ 3*√w := by
  have hz' : |z-X s| < w^5 :=
    lt_of_not_ge fun h => hz (leafShape_zero hφ (by positivity) h)
  obtain ⟨h₁,h₂⟩ := shift_scales hw hsmall
  have h := acoustic_secants hx hv ht hs hstep.1
  rw [abs_le] at hcell
  rw [abs_lt] at hz'
  constructor <;> linarith [hlaunch.1,hlaunch.2,hstep.1,hstep.2,h.1,h.2]

/-- Trace an ordinary d point backward past the time of its birth to
the launch centre, then to the source in its original cell. -/
theorem ordinary_trace (hw : 0 < w) (hsmall : w ≤ 1/16) (hφ : IsLeafKernel φ)
    (hx : LipschitzOnWith K X (Icc 0 H)) (hv : AcousticBand H 1 X)
    (ht : t ∈ Icc 0 H) (hstep : s ∈ Ico t (t+w))
    (hlaunch : X t ∈ Icc (c-2*√w) (c-√w)) (hcell : |x-c| ≤ w/2)
    (hu : u ∈ Icc 0 H) (hsu : s ≤ u) (hz : leafShape φ (w^5) (z-X u) ≠ 0) :
    z+u/2 ≤ X t+t/2+w^5 ∧ X t+t/2+w^5+√w/2 ≤ x+s/2 := by
  have hz' : |z-X u| < w^5 :=
    lt_of_not_ge fun h => hz (leafShape_zero hφ (by positivity) h)
  obtain ⟨h₁,h₂⟩ := shift_scales hw hsmall
  have h := acoustic_secants hx hv ht hu (hstep.1.trans hsu)
  constructor
  · linarith [h.2,(abs_lt.mp hz').2]
  · linarith [hstep.1,hlaunch.2,(abs_le.mp hcell).1]

/-- The mesh bounds make the potential bounded above. A point outside
the principal bound must have a successor with a fixed gain. -/
theorem trace_potential_upper {S : Set (ℝ × ℝ)} {B : ℝ} (hw : 0 < w)
    (hmesh : ∀ p ∈ S, p.1 ≤ H ∧ p.2 ≤ 2)
    (htrace : ∀ p ∈ S, p.2+p.1/2 ≤ B ∨ ∃ q ∈ S, p.2+p.1/2+√w/2 ≤ q.2+q.1/2) :
    ∀ p ∈ S, p.2+p.1/2 ≤ B := by
  intro p hp
  let U := (fun z : ℝ × ℝ => z.2+z.1/2) '' S
  have hU : BddAbove U := by
    refine ⟨2+H/2, ?_⟩
    rintro _ ⟨q,hq,rfl⟩
    dsimp
    linarith [(hmesh q hq).1,(hmesh q hq).2]
  have hne : U.Nonempty := ⟨_,mem_image_of_mem _ hp⟩
  have hmax : sSup U ≤ max B (sSup U - √w/2) := by
    refine csSup_le hne ?_
    rintro _ ⟨q,hq,rfl⟩
    rcases htrace q hq with h|⟨r,hr,h⟩
    · exact h.trans (le_max_left _ _)
    · exact (le_sub_iff_add_le.mpr (h.trans (le_csSup hU (mem_image_of_mem _ hr)))).trans
        (le_max_right _ _)
  have hs : sSup U ≤ B := (le_max_iff.mp hmax).resolve_right (by
    linarith [Real.sqrt_pos.2 hw])
  exact (le_csSup hU (mem_image_of_mem _ hp)).trans hs

/-- Witnesses of a subsequent charge or a past birth. The incident
crossing must itself carry acoustic mass in the mesh. -/
inductive AcousticTrace (H w : ℝ) (φ : ℝ → ℝ) (S : Set (ℝ × ℝ)) (u z : ℝ) : Prop
  | charge {X : ℝ → ℝ} {K : ℝ≥0} {t s c x : ℝ}
      (hx : LipschitzOnWith K X (Icc 0 H)) (hv : AcousticBand H (-1) X)
      (hf : hitUpdate X t (c-2*√w) = X 0) (ht : t ∈ Icc 0 H) (hs : s ∈ Icc 0 H)
      (hstep : s ∈ Ico t (t+w)) (hcharge : leafShape φ (2*w) (x-c) ≠ 0)
      (hu : u ∈ Icc 0 H) (hus : u ≤ s) (hz : leafShape φ (w^5) (z-X u) ≠ 0)
      (hc : (s,x) ∈ S)
  | birth {X : ℝ → ℝ} {K : ℝ≥0} {t s c x : ℝ}
      (hx : LipschitzOnWith K X (Icc 0 H)) (hv : AcousticBand H 1 X)
      (ht : t ∈ Icc 0 H) (hstep : s ∈ Ico t (t+w))
      (hlaunch : X t ∈ Icc (c-2*√w) (c-√w)) (hcell : |x-c| ≤ w/2)
      (hu : u ∈ Icc 0 H) (hsu : s ≤ u) (hz : leafShape φ (w^5) (z-X u) ≠ 0)
      (hc : (s,x) ∈ S)

theorem AcousticTrace.gain {S : Set (ℝ × ℝ)} (h : AcousticTrace H w φ S u z)
    (hw : 0 < w) (hsmall : w ≤ 1/16) (hφ : IsLeafKernel φ) :
    ∃ q ∈ S, z+u/2+√w/2 ≤ q.2+q.1/2 := by
  cases h with
  | charge hx hv hf ht hs hstep hh hu hus hz hc =>
      exact ⟨_, hc, compensator_trace hw hsmall hφ hx hv hf ht hs hstep hh hu hus hz⟩
  | birth hx hv ht hstep hl hcell hu hsu hz hc =>
      obtain ⟨h₁,h₂⟩ := ordinary_trace hw hsmall hφ hx hv ht hstep hl hcell hu hsu hz
      exact ⟨_, hc, (add_le_add_left h₁ _).trans h₂⟩

/-- Once principal points have a uniform potential bound and all other
points have trace witnesses, the last time slice is clear on (0,1). -/
theorem trace_clear {S : Set (ℝ × ℝ)} {D : ℝ} (hw : 0 < w) (hsmall : w ≤ 1/16)
    (hφ : IsLeafKernel φ) (hH : 4*D ≤ H) (hmesh : ∀ p ∈ S, p.1 ≤ H ∧ p.2 ≤ 2)
    (htrace : ∀ p ∈ S, p.2+p.1/2 ≤ H/4+D ∨ AcousticTrace H w φ S p.1 p.2) :
    ∀ x ∈ Ioo (0:ℝ) 1, (H,x) ∉ S := by
  intro x hx hm
  have hb := trace_potential_upper (B := H/4+D) hw hmesh
    (fun p hp => (htrace p hp).imp_right (fun h => h.gain hw hsmall hφ)) (H,x) hm
  dsimp at hb
  linarith [hx.1]

end Glass
