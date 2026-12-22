import Paper.Sections.LaunchCount
import Paper.Sections.AcousticMotion

/-! §8.1. Enumerate every candidate in the closed launch window, starting
from the rightmost. The list and the weights are fixed for a time step. -/
noncomputable section
open Real Set
open scoped NNReal
namespace Glass

variable {w c : ℝ} {P : ℕ} {H₀ : ℝ → ℝ}

def launchSize (w : ℝ) : ℕ := ⌊2 / √w⌋₊ + 1 - ⌈1 / √w⌉₊

def launchOffset (w : ℝ) (i : Fin (launchSize w)) : ℕ := ⌈1 / √w⌉₊ + i.val

def launchGrid (w c : ℝ) (i : Fin (launchSize w)) := c - launchOffset w i * w

theorem launchOffset_iff (hw : 0 < w) (d : ℕ) :
    (∃ i : Fin (launchSize w), launchOffset w i = d) ↔
    √w ≤ d*w ∧ d*w ≤ 2*√w := by
  have hs := sqrt_pos.mpr hw
  have h₁ : √w/w = 1/√w := by
    rw [div_eq_div_iff hw.ne' hs.ne', mul_self_sqrt hw.le, one_mul]
  have h₂ : 2*√w/w = 2/√w := by rw [mul_div_assoc, h₁, mul_one_div]
  rw [← div_le_iff₀ hw, ← le_div_iff₀ hw, h₁, h₂, ← Nat.ceil_le,
      ← Nat.le_floor_iff (by positivity : 0 ≤ 2 / √w)]
  constructor
  · rintro ⟨i,rfl⟩
    have hi := i.isLt
    unfold launchSize at hi
    unfold launchOffset
    omega
  · rintro ⟨hl,hu⟩
    exact ⟨⟨d - ⌈1 / √w⌉₊, by unfold launchSize; omega⟩, Nat.add_sub_of_le hl⟩

theorem launchGrid_complete (hw : 0 < w) (c x : ℝ) :
    x ∈ Set.range (launchGrid w c) ↔
    (∃ d : ℕ, x = c - d*w) ∧ x ∈ Icc (c-2*√w) (c-√w) := by
  constructor
  · rintro ⟨i,rfl⟩
    have h := (launchOffset_iff hw _).mp ⟨i,rfl⟩
    exact ⟨⟨_,rfl⟩,sub_le_sub_left h.2 c,sub_le_sub_left h.1 c⟩
  · rintro ⟨⟨d,rfl⟩,hl,hu⟩
    obtain ⟨i,hi⟩ := (launchOffset_iff hw d).mpr ⟨by linarith,by linarith⟩
    exact ⟨i, by rw [launchGrid,hi]⟩

theorem launchGrid_sorted (hw : 0 < w) (c : ℝ) {i j : Fin (launchSize w)} (hij : i < j) :
    w ≤ launchGrid w c i - launchGrid w c j := by
  have h : launchOffset w i + 1 ≤ launchOffset w j := by
    unfold launchOffset
    omega
  have h' : (launchOffset w i : ℝ) + 1 ≤ launchOffset w j := by exact_mod_cast h
  unfold launchGrid
  linarith [mul_le_mul_of_nonneg_right h' hw.le]

theorem launchGrid_spacing (hw : 0 < w) (c : ℝ) (i j : Fin (launchSize w)) (hne : i ≠ j) :
    w ≤ |launchGrid w c i - launchGrid w c j| := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact (launchGrid_sorted hw c h).trans (le_abs_self _)
  · rw [abs_sub_comm]
    exact (launchGrid_sorted hw c h).trans (le_abs_self _)

theorem launchGrid_inside (hw : 0 < w) (hs : √w ≤ 1/4) (hc : c ∈ Icc (-1/8:ℝ) (9/8))
    (i : Fin (launchSize w)) : launchGrid w c i ∈ Icc (-1:ℝ) 2 := by
  have h := ((launchGrid_complete hw c _).mp ⟨i,rfl⟩).2
  constructor <;> linarith [h.1,h.2,hc.1,hc.2,sqrt_nonneg w]

theorem launchSize_bounds (hw : 0 < w) (hs : √w ≤ 1/4) :
    1 / (2*√w) ≤ (launchSize w : ℝ) ∧ (launchSize w : ℝ) ≤ 2 / √w := by
  have h := sqrt_pos.mpr hw
  have h₁ := Nat.lt_floor_add_one (2 / √w)
  have h₂ := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / √w)
  have h₃ := Nat.floor_le (by positivity : 0 ≤ 2 / √w)
  have h₄ := Nat.le_ceil (1 / √w)
  have h₅ : 4 ≤ 1 / √w := (le_div_iff₀ h).mpr (by linarith)
  have h₆ : 2 / √w = 2 * (1 / √w) := by ring
  have h₇ : 1 / (2*√w) = (1 / √w)/2 := by ring
  have hle : ⌈1 / √w⌉₊ ≤ ⌊2 / √w⌋₊ + 1 := by
    rw [Nat.ceil_le, Nat.cast_add,Nat.cast_one]
    linarith
  unfold launchSize
  rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith

/-- An explicit resolution depending solely on the number of principal waves. -/
def launchResolution (P : ℕ) : ℝ := (1 / (20*((P : ℝ)+1)))^2

theorem launchResolution_pos (P : ℕ) : 0 < launchResolution P := by
  unfold launchResolution
  positivity

theorem launchGrid_small (hw : 0 < w) (hr : w ≤ launchResolution P) :
    √w ≤ 1/4 ∧ 0 < launchSize w ∧ 10 * P ≤ launchSize w := by
  have h := sqrt_pos.mpr hw
  have hs : √w ≤ 1 / (20*((P : ℝ)+1)) := sqrt_le_iff.mpr ⟨by positivity,hr⟩
  have ht : √w * (20*((P : ℝ)+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hs
  have hl : √w ≤ 1/4 := by linarith [show 0 ≤ √w * P by positivity]
  have hb := (launchSize_bounds hw hl).1
  have hn : 0 < (launchSize w : ℝ) := lt_of_lt_of_le (by positivity) hb
  have hp : 10 * (P : ℝ) ≤ 1 / (2*√w) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  exact ⟨hl, by exact_mod_cast hn, by exact_mod_cast hp.trans hb⟩

theorem launchGrid_weights (h : IsCutProfile H₀) (hw : 0 < w) (hr : w ≤ launchResolution P)
    (c : ℝ) (Y : Fin P → ℝ) :
    let X := launchGrid w c
    (∑ i, launchWeight H₀ w X Y i) = 1 ∧
    (∀ i, launchWeight H₀ w X Y i ∈ Icc (0:ℝ) (4*√w)) ∧
    (∀ i, 0 < launchWeight H₀ w X Y i → ∀ j, w < |X i - Y j|) := by
  intro X
  obtain ⟨hs,hn,hp⟩ := launchGrid_small hw hr
  obtain ⟨he,hb,hf⟩ := launchWeight_bounds h hw (launchGrid_spacing hw c) hn hp Y
  have hl := (div_le_iff₀ (by positivity : 0 < 2*√w)).mp (launchSize_bounds hw hs).1
  have hu : 2 / (launchSize w : ℝ) ≤ 4*√w := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact ⟨he,fun i => ⟨(hb i).1,(hb i).2.trans hu⟩,hf⟩

theorem launchGrid_continuous (h : IsCutProfile H₀) (hw : 0 < w) (hr : w ≤ launchResolution P)
    (c : ℝ) :
    Continuous (fun Y : Fin P → ℝ => launchWeight H₀ w (launchGrid w c) Y) := by
  obtain ⟨_,hn,hp⟩ := launchGrid_small hw hr
  exact launchWeight_continuous h hw (launchGrid_spacing hw c) hn hp

/-- The complete support of the moving ordinary shape stays left of every
source point of the cell for the whole step, even at its right endpoint. -/
theorem launchGrid_left (hw : 0 < w) (hs : √w ≤ 1/4)
    {H t s x z : ℝ} {K : ℝ≥0} {X : ℝ → ℝ}
    (hx : LipschitzOnWith K X (Icc 0 H)) (hv : AcousticBand H 1 X)
    (ht : t ∈ Icc 0 H) (ht' : s ∈ Icc 0 H) (hstep : s-t ∈ Icc 0 w)
    (i : Fin (launchSize w)) (he : X t = launchGrid w c i)
    (hc : |x-c| ≤ w/2) (hz : |z-X s| ≤ w^5) :
    0 < x-z ∧ x-z ≤ 3*√w := by
  have hb := ((launchGrid_complete hw c _).mp ⟨i,he.symm⟩).2
  have hd := acoustic_secants hx hv ht ht' (sub_nonneg.mp hstep.1)
  have h₄ : 4*w ≤ √w := by nlinarith [sq_sqrt hw.le, sqrt_nonneg w]
  have hp : w^5 ≤ w := pow_le_of_le_one hw.le (by linarith) (by decide)
  rw [abs_le] at hc hz
  constructor <;> linarith [hb.1,hb.2,hd.1,hd.2,hstep.1,hstep.2]

end Glass
