import Next.PredictFan

noncomputable section
namespace Glass

/-- In one family, retain as many positive labels as the two inputs
and the outgoing wave allow. Only the excess needs new labels. -/
def positiveBirth (x y z : ℝ) : ℝ :=
  max z 0 - min (max z 0) (max x 0 + max y 0)

/-- The retained mass is the largest feasible same-sign mass. -/
theorem positiveBirth_retained (x y z : ℝ) :
    IsGreatest {u : ℝ | 0 ≤ u ∧ u ≤ max z 0 ∧ u ≤ max x 0 + max y 0}
      (max z 0 - positiveBirth x y z) := by
  rw [positiveBirth, sub_sub_cancel]
  exact ⟨⟨le_min (le_max_right _ _) (add_nonneg (le_max_right _ _) (le_max_right _ _)),
    min_le_left _ _, min_le_right _ _⟩, fun _ h => le_min h.2.1 h.2.2⟩

theorem positiveBirth_nonneg (x y z : ℝ) : 0 ≤ positiveBirth x y z :=
  sub_nonneg.mpr (min_le_left _ _)

theorem positiveBirth_zero (x y : ℝ) {z : ℝ} (hz : z ≤ 0) : positiveBirth x y z = 0 := by
  rw [positiveBirth, max_eq_right hz, min_eq_left
    (add_nonneg (le_max_right _ _) (le_max_right _ _)), sub_self]

theorem positiveBirth_le (x y z : ℝ) : positiveBirth x y z ≤ |z - (x+y)| := by
  rw [positiveBirth, sub_le_comm]
  refine le_min (sub_le_self _ (abs_nonneg _)) ?_
  rw [sub_le_iff_le_add]
  refine max_le ?_ (add_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) (abs_nonneg _))
  linarith only [le_max_left x 0, le_max_left y 0, le_abs_self (z - (x+y))]

/-- Negative labels are accounted for separately, by reversing all three signs. -/
def familyBirth (x y z : ℝ) : ℝ :=
  positiveBirth x y z + positiveBirth (-x) (-y) (-z)

theorem familyBirth_nonneg (x y z : ℝ) : 0 ≤ familyBirth x y z :=
  add_nonneg (positiveBirth_nonneg _ _ _) (positiveBirth_nonneg _ _ _)

theorem familyBirth_le (x y z : ℝ) : familyBirth x y z ≤ |z - (x+y)| := by
  rcases le_total 0 z with hz|hz
  · rw [familyBirth, positiveBirth_zero _ _ (neg_nonpos.mpr hz), add_zero]
    exact positiveBirth_le _ _ _
  · rw [familyBirth, positiveBirth_zero _ _ hz, zero_add]
    simpa only [← neg_add, neg_sub_neg, abs_sub_comm] using positiveBirth_le (-x) (-y) (-z)

theorem familyBirth_growth (x y z : ℝ) : |z| ≤ |x| + |y| + familyBirth x y z := by
  have h (u : ℝ) : max u 0 + max (-u) 0 = |u| := posPart_add_negPart u
  linarith only [h x, h y, h z, (positiveBirth_retained x y z).1.2.2,
    (positiveBirth_retained (-x) (-y) (-z)).1.2.2, show familyBirth x y z =
      positiveBirth x y z + positiveBirth (-x) (-y) (-z) from rfl]

/-- New mass across the three physical families. The input slots remain
separate until after retention, including for opposite signs in one family. -/
def strengthMass (i j : Fin 3) (x y : ℝ) (a : ℝ × ℝ × ℝ) : ℝ :=
  let u := waveSlot i x
  let v := waveSlot j y
  familyBirth u.1 v.1 a.1 + familyBirth u.2.1 v.2.1 a.2.1 + familyBirth u.2.2 v.2.2 a.2.2

theorem strengthMass_nonneg (i j : Fin 3) (x y : ℝ) (a : ℝ × ℝ × ℝ) :
    0 ≤ strengthMass i j x y a :=
  add_nonneg (add_nonneg (familyBirth_nonneg _ _ _) (familyBirth_nonneg _ _ _))
    (familyBirth_nonneg _ _ _)

theorem strength_mass (i j : Fin 3) (x y : ℝ) (a : ℝ × ℝ × ℝ) :
    strengthMass i j x y a ≤ 3 * ‖a - (waveSlot i x + waveSlot j y)‖ := by
  let d := a - (waveSlot i x + waveSlot j y)
  have h₁ : |d.1| ≤ ‖d‖ := (Real.norm_eq_abs _).symm.trans_le (norm_fst_le d)
  have h₂ : |d.2.1| ≤ ‖d‖ := (Real.norm_eq_abs _).symm.trans_le
    ((norm_fst_le d.2).trans (norm_snd_le d))
  have h₃ : |d.2.2| ≤ ‖d‖ := (Real.norm_eq_abs _).symm.trans_le
    ((norm_snd_le d.2).trans (norm_snd_le d))
  rw [show 3 * ‖d‖ = ‖d‖ + ‖d‖ + ‖d‖ by ring]
  exact add_le_add (add_le_add ((familyBirth_le _ _ _).trans h₁)
    ((familyBirth_le _ _ _).trans h₂)) ((familyBirth_le _ _ _).trans h₃)

theorem strengthMass_predicted (i j : Fin 3) (x y : ℝ) :
    strengthMass i j x y (waveSlot i x + waveSlot j y) = 0 :=
  le_antisymm (by simpa using strength_mass i j x y (waveSlot i x + waveSlot j y))
    (strengthMass_nonneg _ _ _ _ _)

theorem strengthMass_growth (i j : Fin 3) (x y : ℝ) (a : ℝ × ℝ × ℝ) :
    |a.1| + |a.2.1| + |a.2.2| ≤ |x| + |y| + strengthMass i j x y a := by
  have h (k : Fin 3) (t : ℝ) :
      |(waveSlot k t).1| + |(waveSlot k t).2.1| + |(waveSlot k t).2.2| = |t| := by
    fin_cases k <;> simp [waveSlot]
  unfold strengthMass
  dsimp only
  linarith only [h i x, h j y,
    familyBirth_growth (waveSlot i x).1 (waveSlot j y).1 a.1,
    familyBirth_growth (waveSlot i x).2.1 (waveSlot j y).2.1 a.2.1,
    familyBirth_growth (waveSlot i x).2.2 (waveSlot j y).2.2 a.2.2]

end Glass
