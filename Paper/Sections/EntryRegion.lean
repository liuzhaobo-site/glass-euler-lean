import Paper.Sections.AcousticMotion
import Paper.Sections.LeafShape
import Paper.Sections.Schedule
import Mathlib.Topology.Order.Lattice

/-! §9.1. The region cut out by principal left-moving centres. -/
noncomputable section
open Set Real
open scoped NNReal
namespace Glass

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {D : ι → ℝ → ℝ} {X φ : ℝ → ℝ} {H s t x y w : ℝ} {j k : ℕ} {i : ι}

def entryPsi (D : ι → ℝ → ℝ) (H t x : ℝ) :=
  (Finset.univ.inf' Finset.univ_nonempty
    (fun i => (D i 0 - H/2)/32 + max (x - D i t) 0 / 16)) - x

theorem entryPsi_le (D : ι → ℝ → ℝ) (H t x : ℝ) (i : ι) :
    entryPsi D H t x ≤ (D i 0 - H/2)/32 + max (x - D i t) 0 / 16 - x :=
  sub_le_sub (Finset.inf'_le _ (Finset.mem_univ i)) le_rfl

theorem le_entryPsi {a : ℝ}
    (h : ∀ i, a ≤ (D i 0 - H/2)/32 + max (x - D i t) 0 / 16 - x) :
    a ≤ entryPsi D H t x := by
  rw [entryPsi,le_sub_iff_add_le]
  exact Finset.le_inf' _ _ (fun i _ => le_sub_iff_add_le.mp (h i))

theorem entryPsi_mono (hd : ∀ i, AntitoneOn (D i) (Icc 0 H)) (x : ℝ) :
    MonotoneOn (fun t => entryPsi D H t x) (Icc 0 H) := by
  intro s hs t ht hst
  apply le_entryPsi
  intro i
  apply (entryPsi_le D H s x i).trans
  have h := hd i hs ht hst
  gcongr

/-- A uniform strict decrease along a right-going path. The minimum
may switch between different left-going centres during the interval. -/
theorem entryPsi_decrease
    (ha : (t-s)/2 ≤ X t - X s) (hd : ∀ i, -(3/2)*(t-s) ≤ D i t - D i s)
    (hst : s ≤ t) :
    entryPsi D H t (X t) + 3/8*(t-s) ≤ entryPsi D H s (X s) := by
  apply le_entryPsi
  intro i
  have hm : max (X t-D i t) 0 ≤ max (X s-D i s) 0 + (X t-X s) + 3/2*(t-s) := by
    apply max_le
    · linarith [hd i,le_max_left (X s-D i s) 0]
    · linarith [le_max_right (X s-D i s) 0]
  linarith [entryPsi_le D H t (X t) i]

theorem entryPsi_acoustic {K : ℝ≥0} {L : ι → ℝ≥0}
    (hx : LipschitzOnWith K X (Icc 0 H)) (ha : AcousticBand H (-1) X)
    (hl : ∀ i, LipschitzOnWith (L i) (D i) (Icc 0 H))
    (hd : ∀ i, AcousticBand H 1 (D i)) :
    (∀ x, MonotoneOn (fun t => entryPsi D H t x) (Icc 0 H)) ∧
      StrictAntiOn (fun t => entryPsi D H t (X t)) (Icc 0 H) := by
  constructor
  · apply entryPsi_mono
    intro i s hs t ht hst
    linarith [(acoustic_secants (hl i) (hd i) hs ht hst).2]
  · intro s hs t ht hst
    have h := entryPsi_decrease (H := H) (D := D) (X := X) (s := s) (t := t)
      (by linarith [(acoustic_secants hx ha hs ht hst.le).1])
      (fun i => by linarith [(acoustic_secants (hl i) (hd i) hs ht hst.le).1]) hst.le
    linarith

/-- The half-gap estimate of §8.3 makes each centre a minimizer at itself. -/
theorem entryPsi_at_center
    (hsep : ∀ l, D l 0 ≤ D i 0 → (D i 0 - D l 0)/2 ≤ D i t - D l t) :
    entryPsi D H t (D i t) = (D i 0 - H/2)/32 - D i t := by
  apply le_antisymm
  · simpa using entryPsi_le D H t (D i t) i
  · apply le_entryPsi
    intro l
    rcases le_total (D l 0) (D i 0) with h|h
    · linarith [hsep l h, le_max_left (D i t-D l t) 0]
    · linarith [le_max_right (D i t-D l t) 0]

/-- The whole neighbourhood of a contributing centre is in the selected
region. A radius w suffices for groups of diameter at most w. -/
theorem entryPsi_cell (hφ : IsLeafKernel φ) (hw : 0 < w)
    (hsmall : w ≤ (1/(2:ℝ)^j)/8) (hstart : D i 0 = dyadic H j y)
    (hd : y-w ≤ D i t) {z : ℝ} (hn : φ ((z-y)/w) ≠ 0) (hx : |x-z| ≤ w) :
    entryPsi D H t x ≤ 4/(2:ℝ)^j := by
  have hz := hφ.support (subset_closure hn)
  have h₁ := (lt_div_iff₀ hw).mp hz.1
  have h₂ := (div_lt_iff₀ hw).mp hz.2
  have hm : max (x-D i t) 0 ≤ 3*w :=
    max_le (by linarith [(abs_le.mp hx).2]) (by positivity)
  apply (entryPsi_le D H t x i).trans
  rw [hstart]
  have hh := (dyadic_meeting H y j).2
  rw [show (7/2)/(2:ℝ)^j = 7/2*(1/(2:ℝ)^j) by ring] at hh
  rw [show 4/(2:ℝ)^j = 4*(1/(2:ℝ)^j) by ring]
  linarith [(abs_le.mp hx).1]

theorem entryPsi_cost (hφ : IsLeafKernel φ) (hw : 0 < w)
    (hsmall : w ≤ (1/(2:ℝ)^j)/8) (hstart : D i 0 = dyadic H j y)
    (hd : y-w ≤ D i t) {z a b p' : ℝ}
    (hn : a * b * |p'| * φ ((z-y)/w) ≠ 0) (hx : |x-z| ≤ w) :
    entryPsi D H t x ≤ 4/(2:ℝ)^j :=
  entryPsi_cell hφ hw hsmall hstart hd (right_ne_zero_of_mul hn) hx

/-- Every earlier generation meeting occurs strictly outside the region.
This remains true when the tested point and the principal centre are
both within w of the assigned cell centre. -/
theorem entryPsi_earlier (hkj : k < j) (hsmall : w ≤ (1/(2:ℝ)^j)/8)
    (hstart : D i 0 = dyadic H k y)
    (hsep : ∀ l, D l 0 ≤ D i 0 → (D i 0 - D l 0)/2 ≤ D i t - D l t)
    (hd : |D i t-y| ≤ w) (hx : |x-y| ≤ w) :
    4/(2:ℝ)^j < entryPsi D H t x := by
  have hpow : 2*(2:ℝ)^k ≤ 2^j := by
    rw [mul_comm,← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) hkj
  have hbound : 5/(2:ℝ)^j ≤ (5/2)/(2:ℝ)^k := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hc := entryPsi_at_center (H := H) hsep
  have ha : (D i 0 - H/2)/32 - D i t - 2*w ≤ entryPsi D H t x := by
    apply le_entryPsi
    intro l
    have hu := entryPsi_le D H t (D i t) l
    rw [hc] at hu
    have hm : max (D i t-D l t) 0 ≤ max (x-D l t) 0 + (D i t-x) / 2 + w := by
      apply max_le
      · linarith [(abs_le.mp hd).2,(abs_le.mp hx).1,le_max_left (x-D l t) 0]
      · linarith [(abs_le.mp hd).1,(abs_le.mp hx).2,le_max_right (x-D l t) 0]
    linarith [(abs_le.mp hd).1,(abs_le.mp hx).2]
  rw [hstart] at ha
  have hh : 0 < 1/(2:ℝ)^j := by positivity
  rw [show 5/(2:ℝ)^j = 5*(1/(2:ℝ)^j) by ring] at hbound
  rw [show 4/(2:ℝ)^j = 4*(1/(2:ℝ)^j) by ring]
  linarith [(dyadic_meeting H y k).1,(abs_le.mp hd).2]

end Glass
