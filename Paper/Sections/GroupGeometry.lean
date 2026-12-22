import Paper.Sections.CutGeometry
import Paper.Sections.CutWeight
import Paper.Sections.CutIntegral

/-! §7.2. The cut array for a finite list of centres. Its positive entries
form interval classes. The diameter and spacing statements use only rigid
motion of the individual pair up to the instant under consideration. -/
noncomputable section
open Set Real
open scoped ContDiff
namespace Glass

variable {N : ℕ} {Y X : Fin N → ℝ} {i j k : Fin N} {H₀ : ℝ → ℝ} {w B H t : ℝ}

/-- Constant right extension permits use of the natural-index gap lemmas.
All gaps in the array use only the original finite list. -/
private def extendCenter (Y : Fin N → ℝ) (n : ℕ) : ℝ :=
  if h : 0 < N then Y ⟨min n (N-1),by omega⟩ else 0

private theorem extend_eq (Y : Fin N → ℝ) (i : Fin N) : extendCenter Y i.val = Y i := by
  unfold extendCenter
  rw [dite_eq_left (show 0 < N from lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)]
  congr 1
  apply Fin.ext
  simp only
  omega

private theorem extend_mono (h : Monotone Y) : Monotone (extendCenter Y) := by
  intro a b hab
  unfold extendCenter
  split
  · apply h
    change min a (N-1) ≤ min b (N-1)
    omega
  · exact le_rfl

private theorem extend_continuous : Continuous (fun Y : Fin N → ℝ => extendCenter Y) := by
  apply continuous_pi
  intro n
  by_cases hn : 0 < N
  · simp only [extendCenter,dite_eq_left hn]
    exact continuous_apply _
  · simp only [extendCenter,dite_eq_right hn]
    exact continuous_const

def orderedGap (Y : Fin N → ℝ) (i j : Fin N) : ℝ :=
  if h : i.val < j.val then initialGap (extendCenter Y) i.val j.val h
  else if h : j.val < i.val then initialGap (extendCenter Y) j.val i.val h else 0

abbrev groupWeight (H₀ : ℝ → ℝ) (w : ℝ) (Y : Fin N → ℝ) :=
  cutArray H₀ w (orderedGap Y)

theorem orderedGap_symm (Y : Fin N → ℝ) (i j : Fin N) :
    orderedGap Y i j = orderedGap Y j i := by
  unfold orderedGap
  rcases lt_trichotomy i.val j.val with h|h|h
  · rw [dite_eq_left h,dite_eq_right (not_lt.mpr h.le),dite_eq_left h]
  · simp [h]
  · rw [dite_eq_right (not_lt.mpr h.le),dite_eq_left h,dite_eq_left h]

theorem orderedGap_continuous (i j : Fin N) :
    Continuous (fun Y : Fin N → ℝ => orderedGap Y i j) := by
  by_cases h : i.val < j.val
  · simp only [orderedGap,dite_eq_left h]
    exact (initialGap_continuous h).comp extend_continuous
  by_cases h' : j.val < i.val
  · simp only [orderedGap,dite_eq_right h,dite_eq_left h']
    exact (initialGap_continuous h').comp extend_continuous
  simp only [orderedGap,dite_eq_right h,dite_eq_right h']
  exact continuous_const

theorem groupWeight_continuous (hc : IsCutProfile H₀) (w : ℝ) (i j : Fin N) :
    Continuous (fun z : (Fin N → ℝ) × ℝ => groupWeight H₀ w z.1 z.2 i j) := by
  by_cases he : i = j
  · simp only [groupWeight,cutArray,ite_eq_left he]
    exact continuous_const
  simp only [groupWeight,cutArray,ite_eq_right he,cutWeight]
  exact hc.smooth.continuous.comp
    (((continuous_const.sub ((orderedGap_continuous i j).comp continuous_fst)).div_const _).sub
      (continuous_snd.div_const _))

theorem groupWeight_smooth (hc : IsCutProfile H₀) (w : ℝ) (Y : Fin N → ℝ) (i j : Fin N) :
    ContDiff ℝ ∞ (fun s => groupWeight H₀ w Y s i j) := by
  by_cases he : i = j
  · simp only [groupWeight,cutArray,ite_eq_left he]
    exact contDiff_const
  simp only [groupWeight,cutArray,ite_eq_right he]
  exact cutWeight_smooth hc w _

theorem groupWeight_symm (H₀ : ℝ → ℝ) (w : ℝ) (Y : Fin N → ℝ) (t : ℝ) (i j : Fin N) :
    groupWeight H₀ w Y t i j = groupWeight H₀ w Y t j i := by
  by_cases he : i = j
  · rw [he]
  simp only [groupWeight,cutArray,ite_eq_right he,ite_eq_right (Ne.symm he),orderedGap_symm Y i j]

private theorem weight_lt_iff (hc : IsCutProfile H₀) (hw : 0 < w) (h : i < j) :
    0 < groupWeight H₀ w Y t i j ↔
      initialGap (extendCenter Y) i.val j.val h < w^4*(1-t*√w) := by
  simp only [groupWeight,cutArray,ite_eq_right (ne_of_lt h),orderedGap,
    dite_eq_left (show i.val < j.val from h),cutWeight_pos hc hw]

theorem groupWeight_pos (hc : IsCutProfile H₀) (hw : 0 < w) (Y : Fin N → ℝ)
    (t : ℝ) (i j : Fin N) :
    0 < groupWeight H₀ w Y t i j ↔
      ∀ a b : Fin N, b.val = a.val + 1 → min i.val j.val ≤ a.val →
        a.val < max i.val j.val → Y b - Y a < w^4*(1-t*√w) := by
  have haux (l m : Fin N) (hl : l < m) :
      0 < groupWeight H₀ w Y t l m ↔
        ∀ a b : Fin N, b.val = a.val + 1 → l.val ≤ a.val →
          a.val < m.val → Y b - Y a < w^4*(1-t*√w) := by
    rw [weight_lt_iff hc hw hl,initialGap_lt_iff]
    constructor
    · intro h a b he ha hb
      have hg := h a.val ha hb
      rwa [← he,extend_eq,extend_eq] at hg
    · intro h n hn hm
      let a : Fin N := ⟨n,by omega⟩
      let b : Fin N := ⟨n+1,by omega⟩
      rw [show n + 1 = b.val from rfl,extend_eq,show n = a.val from rfl,extend_eq]
      exact h a b rfl hn hm
  rcases lt_trichotomy i j with h|rfl|h
  · rw [min_eq_left (show i.val ≤ j.val from h.le),max_eq_right (show i.val ≤ j.val from h.le)]
    exact haux i j h
  · exact ⟨fun _ _ _ _ _ _ => by omega,fun _ => by simp [groupWeight,cutArray]⟩
  · rw [groupWeight_symm H₀ w Y t i j,min_eq_right (show j.val ≤ i.val from h.le),
        max_eq_left (show j.val ≤ i.val from h.le)]
    exact haux j i h

theorem group_equivalence (hc : IsCutProfile H₀) (hw : 0 < w)
    (Y : Fin N → ℝ) (t : ℝ) :
    Equivalence (fun i j => 0 < groupWeight H₀ w Y t i j) := by
  constructor
  · intro i
    simp [groupWeight,cutArray]
  · intro i j h
    rwa [groupWeight_symm] at h
  · intro i j k hij hjk
    rw [groupWeight_pos hc hw] at hij hjk ⊢
    intro a b hab h₁ h₂
    by_cases h : min i.val j.val ≤ a.val ∧ a.val < max i.val j.val
    · exact hij a b hab h.1 h.2
    exact hjk a b hab (by omega) (by omega)

theorem group_cross_zero (hc : IsCutProfile H₀) (hw : 0 < w)
    (hn : ¬0 < groupWeight H₀ w Y t i j) :
    groupWeight H₀ w Y t i j = 0 ∧ deriv (fun s => groupWeight H₀ w Y s i j) t = 0 := by
  have hij : i ≠ j := by rintro rfl; simp [groupWeight,cutArray] at hn
  simp only [groupWeight,cutArray,ite_eq_right hij] at hn ⊢
  exact cutWeight_separated hc hw (le_of_not_gt (mt (cutWeight_pos hc hw _ _).mpr hn))

theorem group_diameter (hc : IsCutProfile H₀) (hw : 0 < w) (hY : Monotone Y)
    (ht : 0 ≤ t) (hB : N * w^2 ≤ B) (hp : 0 < groupWeight H₀ w Y t i j)
    (he : X j - X i = Y j - Y i) : |X j - X i| ≤ B*w^2 := by
  have haux (l m : Fin N) (hl : l < m) (hg : 0 < groupWeight H₀ w Y t l m) :
      |Y m - Y l| ≤ B*w^2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hY hl.le))]
    have h := cut_group_bound (X := extendCenter Y) (show l.val < m.val from hl) ht
      ((weight_lt_iff hc hw hl).mp hg) (by omega : m.val-l.val ≤ N) hB rfl
    rwa [extend_eq, extend_eq] at h
  rw [he]
  rcases lt_trichotomy i j with h|rfl|h
  · exact haux i j h hp
  · have hb := (show 0 ≤ (N:ℝ)*w^2 by positivity).trans hB
    rw [sub_self,abs_zero]
    positivity
  · rw [abs_sub_comm]
    rw [groupWeight_symm] at hp
    exact haux j i h hp

theorem group_separation (hc : IsCutProfile H₀) (hw : 0 < w) (hY : Monotone Y)
    (ht : t ∈ Icc 0 H) (hH : H * √w ≤ 1/2) (hij : i < j)
    (hn : ¬0 < groupWeight H₀ w Y t i j)
    (he : X j - X i = Y j - Y i) : w^4/2 ≤ X j - X i := by
  have hcut := le_of_not_gt (mt (weight_lt_iff hc hw hij).mpr hn)
  have h := cut_separation (X := extendCenter X) (extend_mono hY)
    (show i.val < j.val from hij) ht hH hcut (by simpa only [extend_eq] using he)
  rwa [extend_eq,extend_eq] at h

theorem group_interval (hc : IsCutProfile H₀) (hw : 0 < w)
    (hp : 0 < groupWeight H₀ w Y t i j) (hik : i ≤ k) (hkj : k ≤ j) :
    0 < groupWeight H₀ w Y t i k ∧ 0 < groupWeight H₀ w Y t k j := by
  rw [groupWeight_pos hc hw] at hp
  rw [groupWeight_pos hc hw,groupWeight_pos hc hw]
  constructor <;> intro a b hab h₁ h₂ <;> exact hp a b hab (by omega) (by omega)

/-- Groups may split as time increases, but cannot merge again. -/
theorem group_earlier (hc : IsCutProfile H₀) (hw : 0 < w)
    {s : ℝ} (hst : s ≤ t) (hp : 0 < groupWeight H₀ w Y t i j) :
    0 < groupWeight H₀ w Y s i j := by
  rw [groupWeight_pos hc hw] at hp ⊢
  intro a b hab h₁ h₂
  exact (hp a b hab h₁ h₂).trans_le (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hst (sqrt_nonneg _)) _) (by positivity))

/-- The activeMass used in the time-integrated cut estimate is constant
on each group, also at the instant when a zero weight splits two groups. -/
theorem group_activeMass (hc : IsCutProfile H₀) (hw : 0 < w)
    (hp : 0 < groupWeight H₀ w Y t i j) (m : Fin N → ℝ) :
    activeMass (groupWeight H₀ w Y t) m i = activeMass (groupWeight H₀ w Y t) m j := by
  have h := group_equivalence hc hw Y t
  apply Finset.sum_congr rfl
  intro k _
  have he : 0 < groupWeight H₀ w Y t i k ↔ 0 < groupWeight H₀ w Y t j k :=
    ⟨fun h' => h.trans (h.symm hp) h',fun h' => h.trans hp h'⟩
  simp only [he]

theorem group_envelope (hc : IsCutProfile H₀) (hw : 0 < w) (hw' : w ≤ 1)
    (hY : Monotone Y) (ht : 0 ≤ t) (hB : N * w^2 ≤ B)
    (hp : 0 < groupWeight H₀ w Y t i j) (he : X j - X i = Y j - Y i)
    {x y : ℝ} (hx : |x-X i| ≤ w^5) (hy : |y-X j| ≤ w^5) :
    |x-y| ≤ (B+2)*w^2 := by
  have hd := abs_le.mp (group_diameter hc hw hY ht hB hp he)
  have hpow : w^5 ≤ w^2 := pow_le_pow_of_le_one hw.le hw' (by decide)
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith

end Glass
