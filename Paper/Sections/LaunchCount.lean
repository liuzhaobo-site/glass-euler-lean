import Paper.Sections.CutWeight
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Order.Lattice

/-! §8.1. Normalization of the ordinary d birth weights at a launch.
The candidate positions are fixed for the step. Continuity is joint in both
lists of positions at every configuration with a positive denominator. -/
noncomputable section
open Finset
namespace Glass

variable {N P : ℕ} {X : Fin N → ℝ} {Y : Fin P → ℝ} {w : ℝ} {H₀ : ℝ → ℝ}

/-- Bin the offsets in intervals of length w. Spacing makes the bin map
injective even when one position is exactly on a bin boundary. -/
theorem launch_near_count (hw : 0 < w)
    (hx : ∀ i j, i ≠ j → w ≤ |X i - X j|) (c : ℝ) :
    #(univ.filter (fun i => |X i - c| < 2*w)) ≤ 5 := by
  let b := fun i => ⌊(X i-c)/w⌋
  have hbin (i : Fin N) : (b i : ℝ)*w ≤ X i-c ∧ X i-c < ((b i : ℝ)+1)*w :=
    ⟨(le_div_iff₀ hw).mp (Int.floor_le _), (div_lt_iff₀ hw).mp (Int.lt_floor_add_one _)⟩
  calc
    _ ≤ #(Icc (-2 : ℤ) 2) := by
      apply card_le_card_of_injOn b
      · intro i hi
        obtain ⟨h₁,h₂⟩ := abs_lt.mp (mem_filter.mp hi).2
        have hl : (-2:ℤ) ≤ b i := by
          by_contra! he
          have ht : (b i : ℝ) + 1 ≤ -2 := by exact_mod_cast (show b i + 1 ≤ -2 by omega)
          linarith [(hbin i).2,mul_le_mul_of_nonneg_right ht hw.le]
        have hu : (b i : ℝ) < 2 := by
          by_contra! he
          linarith [(hbin i).1,mul_le_mul_of_nonneg_right he hw.le]
        exact mem_Icc.mpr ⟨hl,by exact_mod_cast hu.le⟩
      · intro i _ j _ hij
        by_contra hne
        obtain ⟨li,ui⟩ := hbin i
        obtain ⟨lj,uj⟩ := hbin j
        rw [hij] at li ui
        exact (hx i j hne).not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)
    _ = 5 := by rw [Int.card_Icc]; norm_num

/-- With no principal wave, the distance convention gives weight one. -/
def launchDistance (w x : ℝ) (Y : Fin P → ℝ) : ℝ :=
  if h : (univ : Finset (Fin P)).Nonempty then
    univ.inf' h (fun j => |x-Y j|) else 2*w

def launchRaw (H₀ : ℝ → ℝ) (w x : ℝ) (Y : Fin P → ℝ) : ℝ :=
  H₀ (launchDistance w x Y / w - 1)

def launchWeight (H₀ : ℝ → ℝ) (w : ℝ) (X : Fin N → ℝ) (Y : Fin P → ℝ) (i : Fin N) : ℝ :=
  launchRaw H₀ w (X i) Y / ∑ j, launchRaw H₀ w (X j) Y

theorem launchRaw_range (h : IsCutProfile H₀) (w x : ℝ) (Y : Fin P → ℝ) :
    launchRaw H₀ w x Y ∈ Set.Icc (0:ℝ) 1 := h.range _

theorem launchRaw_one (h : IsCutProfile H₀) (hw : 0 < w) {x : ℝ}
    (hy : ∀ j, 2*w ≤ |x-Y j|) :
    launchRaw H₀ w x Y = 1 := by
  have hd : 2*w ≤ launchDistance w x Y := by
    unfold launchDistance
    split
    · exact (Finset.le_inf'_iff _ _).mpr (fun j _ => hy j)
    · exact le_rfl
  exact h.right _ (by linarith [(le_div_iff₀ hw).mpr hd])

theorem launchRaw_far (h : IsCutProfile H₀) (hw : 0 < w) {x : ℝ}
    (hp : 0 < launchRaw H₀ w x Y) (j : Fin P) :
    w < |x-Y j| := by
  have hd : launchDistance w x Y ≤ |x-Y j| := by
    rw [launchDistance, dite_eq_left (show (univ : Finset (Fin P)).Nonempty from ⟨j,mem_univ _⟩)]
    exact Finset.inf'_le (fun i => |x-Y i|) (mem_univ j)
  by_contra! hh
  have he := (div_le_one hw).mpr (hd.trans hh)
  exact hp.ne' (h.left _ (sub_nonpos.mpr he))

theorem launchRaw_sum (h : IsCutProfile H₀) (hw : 0 < w)
    (hx : ∀ i j, i ≠ j → w ≤ |X i - X j|) (hsize : 10 * P ≤ N) (Y : Fin P → ℝ) :
    (N : ℝ)/2 ≤ ∑ i, launchRaw H₀ w (X i) Y := by
  let near := fun j => univ.filter (fun i => |X i - Y j| < 2*w)
  let bad := univ.biUnion near
  let good := univ \ bad
  have hbad : bad.card ≤ P * 5 := by
    simpa only [card_univ, Fintype.card_fin] using
      card_biUnion_le_card_mul univ near 5 (fun j _ => launch_near_count hw hx (Y j))
  have hgood : N ≤ 2 * good.card := by
    rw [show good = univ \ bad from rfl, card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin]
    omega
  have hone (i) (hi : i ∈ good) : launchRaw H₀ w (X i) Y = 1 := by
    apply launchRaw_one h hw
    intro j
    by_contra! he
    exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
  calc
    _ ≤ (good.card : ℝ) := by
      have he : (N : ℝ) ≤ 2 * good.card := by exact_mod_cast hgood
      linarith
    _ = ∑ i ∈ good, launchRaw H₀ w (X i) Y := by
      rw [sum_congr rfl hone]
      simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => (launchRaw_range h _ _ _).1)

theorem launchWeight_bounds (h : IsCutProfile H₀) (hw : 0 < w)
    (hx : ∀ i j, i ≠ j → w ≤ |X i - X j|) (hN : 0 < N) (hsize : 10 * P ≤ N) (Y : Fin P → ℝ) :
    (∑ i, launchWeight H₀ w X Y i) = 1 ∧
    (∀ i, launchWeight H₀ w X Y i ∈ Set.Icc (0:ℝ) (2/N)) ∧
    (∀ i, 0 < launchWeight H₀ w X Y i → ∀ j, w < |X i - Y j|) := by
  have hb := launchRaw_sum h hw hx hsize Y
  have hp : 0 < (N : ℝ)/2 := by positivity
  have hd := hp.trans_le hb
  unfold launchWeight
  refine ⟨by rw [← sum_div, div_self hd.ne'],?_,?_⟩
  · intro i
    have hr := launchRaw_range h w (X i) Y
    refine ⟨div_nonneg hr.1 hd.le,?_⟩
    calc
      _ ≤ 1 / (∑ j, launchRaw H₀ w (X j) Y) := div_le_div_of_nonneg_right hr.2 hd.le
      _ ≤ 1 / ((N : ℝ)/2) := div_le_div_of_nonneg_left zero_le_one hp hb
      _ = _ := by rw [div_div_eq_mul_div,one_mul]
  · intro i hi j
    rw [lt_div_iff₀ hd,zero_mul] at hi
    exact launchRaw_far h hw hi j

theorem launchRaw_continuous (h : IsCutProfile H₀) (w : ℝ) :
    Continuous (fun z : ℝ × (Fin P → ℝ) => launchRaw H₀ w z.1 z.2) := by
  have hd : Continuous (fun z : ℝ × (Fin P → ℝ) => launchDistance w z.1 z.2) := by
    unfold launchDistance
    by_cases hp : (univ : Finset (Fin P)).Nonempty
    · simp only [dite_eq_left hp]
      exact Continuous.finset_inf'_apply
        (f := fun j (z : ℝ × (Fin P → ℝ)) => |z.1 - z.2 j|) hp
        fun j _ => by
          have hj : Continuous (fun Y : Fin P → ℝ => Y j) := continuous_apply j
          exact (continuous_fst.sub (hj.comp continuous_snd)).abs
    · simp only [dite_eq_right hp]
      exact continuous_const
  exact h.smooth.continuous.comp ((hd.div_const w).sub continuous_const)

set_option maxHeartbeats 500000 in
theorem launchWeight_continuousAt (h : IsCutProfile H₀) (hw : 0 < w)
    (hx : ∀ i j, i ≠ j → w ≤ |X i - X j|) (hN : 0 < N) (hsize : 10 * P ≤ N) (Y : Fin P → ℝ) :
    ContinuousAt (fun z : (Fin N → ℝ) × (Fin P → ℝ) => launchWeight H₀ w z.1 z.2) (X,Y) := by
  have hd := (show 0 < (N : ℝ)/2 by positivity).trans_le (launchRaw_sum h hw hx hsize Y)
  have hi (i : Fin N) : Continuous (fun z : (Fin N → ℝ) × (Fin P → ℝ) =>
      launchRaw H₀ w (z.1 i) z.2) := by
    have hj : Continuous (fun X : Fin N → ℝ => X i) := continuous_apply i
    exact (launchRaw_continuous (P := P) h w).comp
      ((hj.comp continuous_fst).prodMk continuous_snd)
  have hs : Continuous (fun z : (Fin N → ℝ) × (Fin P → ℝ) =>
      ∑ i, launchRaw H₀ w (z.1 i) z.2) := continuous_finsetSum _ (fun i _ => hi i)
  apply continuousAt_pi.mpr
  intro i
  exact (hi i).continuousAt.div hs.continuousAt hd.ne'

theorem launchWeight_continuous (h : IsCutProfile H₀) (hw : 0 < w)
    (hx : ∀ i j, i ≠ j → w ≤ |X i - X j|) (hN : 0 < N) (hsize : 10 * P ≤ N) :
    Continuous (fun Y : Fin P → ℝ => launchWeight H₀ w X Y) :=
  continuous_iff_continuousAt.mpr fun Y =>
    (launchWeight_continuousAt h hw hx hN hsize Y).comp
      (continuous_const.prodMk continuous_id).continuousAt

end Glass
