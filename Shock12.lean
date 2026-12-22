import Strip12
import SpeedBand12
noncomputable section
namespace Glass.Walk12.Chain
open New12 Initial12 Interaction12 Evolution12 StartRow12

theorem jump_data {γ δ : ℝ} {K : Set Point} {b : SlabData}
    (h : RowOK γ δ K b) (j : Fin b.m) (hj : orientation (b.f j) = -1) :
    family (b.f j) = 2 ∧
    (b.p j.val).1 = (b.p (j.val+1)).1 + size (b.f j) ∧
    |b.s j - acousticC γ (b.p (j.val+1)).1 (b.p (j.val+1)).2.2 * chi γ (size (b.f j))| ≤ δ := by
  have ha := (h j).1
  cases he : b.f j with
  | auxiliary e => simp [he,orientation,family] at hj
  | wave a i d =>
    rw [he] at ha hj
    have hi : i = 2 := by
      fin_cases i <;> simp [orientation,family] at hj ⊢
    subst i
    have hd : d < 0 := by
      by_contra! hn
      norm_num [orientation,family,shock,hn] at hj
    obtain ⟨_,hq,_,_,_,hv⟩ := ha
    have hs : size (SliceFront.wave a 2 d) = -d := by
      simp [size,SliceFront.extra,SliceFront.physicalMass,abs_of_neg hd]
    rw [hs,hq]
    refine ⟨rfl,by simp [spaceWave],?_⟩
    simpa [hd.le,rowShockSpeed] using hv


def rightBudget (b : SlabData) (j : ℕ) :=
  ∑ i : Fin b.m with j < i.val ∨ fam b i.val ≠ 2, size (b.f i)
def smallCost (C : ℝ) (b : SlabData) := 8*C*acoustic b*mass b
def rearCost (C : ℝ) (b : SlabData) (j : ℕ) := other true b j + smallCost C b
def frontCost (D C : ℝ) (b : SlabData) (j : ℕ) := (D+1)*(rightBudget b j + smallCost C b)

namespace Base
variable {γ δ ε C X D : ℝ} {K : Set Point} {B m : ℕ} {x : Chain}
    (h : x.Base γ δ ε C X K B)

theorem actual_speed (sel : h.Selected m) (H : Box γ D ε K) (hg : 1 < γ)
    (hc : 0 ≤ C) (hs : 8*C*mass (x.b 0) ≤ 1)
    (j : Fin (x.b 0).m) (hdir : orientation ((x.b 0).f j) = -1)
    (hpos : 2 ≤ slabPos (x.b 0) 0 j) (n : ℕ) (hn : n ≤ x.n) (ht : x.t n ≤ 2)
    {b r : ℝ} (hb : b ∈ Set.Icc (0:ℝ) (1/8)) (hr : r ≤ 1/16) (hd : δ ≤ r)
    (hleak : leakage C (x.b 0) ≤ r)
    (ha : frontCost D C (x.b 0) j.val ≤ r) (hu : rearCost C (x.b 0) j.val ≤ r)
    (hw : |size ((x.b 0).f j) - b| ≤ r) (hgap : 2*r < b) :
    ∃ l : Fin (x.b n).m, h.labels.loc n (h.key j) = l.val ∧
      orientation ((x.b n).f l) = -1 ∧ |size ((x.b n).f l) - b| ≤ 2*r ∧
      ‖(x.b n).p (l.val+1)-base γ‖ ≤ frontCost D C (x.b 0) j.val ∧
      |(x.b n).s l - chi γ b| ≤ 7*r := by
  have hf := (jump_data (h.rows 0 (Nat.zero_le _)).legal j hdir).1
  obtain ⟨h₁,h₂⟩ := abs_le.mp hw
  have hl : leakage C (x.b 0) < size ((x.b 0).f j) := by linarith
  obtain ⟨hp,l,hloc,ho,hlo,_⟩ := h.main_wave sel hc hs j hdir hpos hl n hn ht
  have hhi := h.upper sel hc hs n hn ht j hf hp hpos l hloc
  have hfront := h.ahead_state H sel hc hs n hn j hf hp l hloc
  have hm : |size ((x.b n).f l) - b| ≤ 2*r := by
    unfold rearCost smallCost at hu
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,hu,hhi,hlo,hleak]
  refine ⟨l,hloc,ho,hm,hfront,?_⟩
  let z := (x.b n).p (l.val+1) - base γ
  have hz : ‖z‖ ≤ r := hfront.trans ha
  have hq : |((x.b n).p (l.val+1)).1| ≤ r := by
    simpa [z,base] using (norm_fst_le z).trans hz
  have hs' : |((x.b n).p (l.val+1)).2.2 - entropy γ (reference γ)| ≤ r :=
    (norm_snd_le z.2).trans ((norm_snd_le z).trans hz)
  exact front_speed_error hg hb hr hq hs' hm ((jump_data (h.rows n hn).legal l ho).2.2.trans hd)
end Base
end Glass.Walk12.Chain


