import Evolution12
open Set
namespace Glass.New12
noncomputable section

/-- Local update data at a pair of adjacent incident fronts. The outgoing
fan may be empty. All coincident fronts are evaluated by their right traces. -/
structure Replace (b : SlabData) (t : ℝ) (s : Splice) where
  room : s.k + 2 ≤ b.m
  x : ℕ → ℝ
  coord : ∀ i : Fin b.m, slabPos b t i = x i.val
  mono : MonotoneOn x (Iio b.m)
  hit : x s.k = x (s.k+1)
  localState : ℕ → ℝ × ℝ × ℝ
  left : localState 0 = b.p s.k
  right : localState s.w = b.p (s.k+2)
  localFront : Fin s.w → SliceFront
  velocity : ℕ → ℝ

namespace Replace
variable {b : SlabData} {t : ℝ} {s : Splice} (d : Replace b t s)

def len (_ : Replace b t s) := b.m-2+s.w

def coord' (i : ℕ) := if i < s.k then d.x i else
  if i < s.k+s.w then d.x s.k else d.x (i-s.w+2)

def state' (i : ℕ) := if i < s.k then b.p i else
  if i ≤ s.k+s.w then d.localState (i-s.k) else b.p (i-s.w+2)

def front' (i : Fin d.len) : SliceFront :=
  if h : i.val < s.k then b.f ⟨i.val,by have := d.room; omega⟩ else
  if h' : i.val < s.k+s.w then d.localFront ⟨i.val-s.k,by omega⟩
  else b.f ⟨i.val-s.w+2,by have := i.isLt; unfold len at this; have := d.room; omega⟩

def row : SlabData where
  m := d.len
  p := d.state'
  f := d.front'
  s i := d.velocity i.val
  a i := d.coord' i.val - d.velocity i.val*t

theorem pos (i : Fin d.row.m) : slabPos d.row t i = d.coord' i.val := by
  simp [slabPos,row]

theorem sorted : Monotone (slabPos d.row t) := by
  intro i j hij
  rw [d.pos,d.pos]
  have hj : j.val < b.m-2+s.w := j.isLt
  have hi := d.room
  change i.val ≤ j.val at hij
  unfold coord'
  split_ifs <;> first | omega | apply d.mono <;> (try simp only [mem_Iio]) <;> omega

theorem shift_pos (i : Fin b.m) (hi : s.fits i.val) :
    ∃ j : Fin d.row.m, j.val = s.shift i.val ∧ slabPos d.row t j = slabPos b t i := by
  have hr := d.room
  unfold Splice.fits at hi
  have hj : s.shift i.val < b.m-2+s.w := by
    unfold Splice.shift
    split_ifs <;> omega
  refine ⟨⟨_,hj⟩,rfl,?_⟩
  rw [d.pos,d.coord]
  change d.coord' (s.shift i.val) = d.x i.val
  unfold Splice.shift coord'
  split_ifs <;> first | omega | rfl | exact congrArg d.x (by omega) |
    exact d.hit.trans (congrArg d.x (by omega))

def count (z : SlabData) (τ y : ℝ) :=
  (Finset.univ.filter fun i => slabPos z τ i ≤ y).card

theorem rank {z : SlabData} {τ : ℝ} (h : Monotone (slabPos z τ)) (i : Fin z.m) (y : ℝ) :
    i.val < count z τ y ↔ slabPos z τ i ≤ y :=
  Fin.lt_card_filter_univ_iff_apply_of_imp (j := i) (fun j => slabPos z τ j ≤ y)
    (fun _ _ h₁ h₂ => (h h₁).trans h₂)

theorem bound (z : SlabData) (τ y : ℝ) : count z τ y ≤ z.m :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

include d in
theorem old_sorted : Monotone (slabPos b t) := by
  intro i j h
  rw [d.coord,d.coord]
  exact d.mono i.isLt j.isLt h

theorem cut_before (y : ℝ) (hy : y < d.x s.k) :
    count b t y ≤ s.k ∧ count d.row t y = count b t y := by
  have hr := d.room
  have ha : count b t y ≤ s.k := by
    by_contra! h
    have hx := (rank d.old_sorted ⟨s.k,by omega⟩ y).mp h
    rw [d.coord] at hx
    exact hy.not_ge hx
  refine ⟨ha,?_⟩
  have hb : count d.row t y ≤ s.k := by
    by_contra! h
    have hi := bound d.row t y
    change count d.row t y ≤ b.m-2+s.w at hi
    have hx := (rank d.sorted ⟨s.k,by change s.k < b.m-2+s.w; omega⟩ y).mp h
    rw [d.pos] at hx
    change d.coord' s.k ≤ y at hx
    apply hy.not_ge
    refine le_trans ?_ hx
    unfold coord'
    split_ifs <;> first | omega | exact le_rfl |
      apply d.mono <;> (try simp only [mem_Iio]) <;> omega
  have he (i : ℕ) (hi : i < s.k) : i < count d.row t y ↔ i < count b t y := by
    have hn := rank d.sorted ⟨i,by change i < b.m-2+s.w; omega⟩ y
    have ho := rank d.old_sorted ⟨i,by omega⟩ y
    rw [d.pos] at hn
    rw [d.coord] at ho
    exact hn.trans ((by simp [coord',hi] : d.coord' i ≤ y ↔ d.x i ≤ y).trans ho.symm)
  rcases lt_trichotomy (count d.row t y) (count b t y) with h|h|h
  · exact False.elim ((lt_irrefl _) ((he _ (h.trans_le ha)).mpr h))
  · exact h
  · exact False.elim ((lt_irrefl _) ((he _ (h.trans_le hb)).mp h))

theorem suffix (y : ℝ) (hy : d.x s.k ≤ y) :
    s.k+2 ≤ count b t y ∧ count d.row t y + 2 = count b t y + s.w := by
  have hr := d.room
  have ha : s.k+2 ≤ count b t y := by
    apply (rank d.old_sorted ⟨s.k+1,by omega⟩ y).mpr
    rw [d.coord]
    exact d.hit.symm.trans_le hy
  have hb : s.k+s.w ≤ count d.row t y := by
    by_contra! h
    have hx := rank d.sorted ⟨count d.row t y,by change count d.row t y < b.m-2+s.w; omega⟩ y
    rw [d.pos] at hx
    apply lt_irrefl (count d.row t y)
    apply hx.mpr
    refine le_trans ?_ hy
    change d.coord' (count d.row t y) ≤ d.x s.k
    unfold coord'
    split_ifs <;> first | omega | exact le_rfl |
      apply d.mono <;> (try simp only [mem_Iio]) <;> omega
  refine ⟨ha,?_⟩
  have he (i : ℕ) (hi : s.k+2 ≤ i) (hl : i < b.m) :
      i-2+s.w < count d.row t y ↔ i < count b t y := by
    have hn := rank d.sorted ⟨i-2+s.w,by change i-2+s.w < b.m-2+s.w; omega⟩ y
    have ho := rank d.old_sorted ⟨i,hl⟩ y
    rw [d.pos] at hn
    rw [d.coord] at ho
    have heq : d.coord' (i-2+s.w) = d.x i := by
      unfold coord'
      split_ifs <;> first | omega | exact congrArg d.x (by omega)
    exact hn.trans ((iff_of_eq (congrArg (fun z => z ≤ y) heq)).trans ho.symm)
  have ho := bound b t y
  have hn := bound d.row t y
  change count d.row t y ≤ b.m-2+s.w at hn
  by_contra h
  rcases lt_or_gt_of_ne h with h|h
  · have := he (count d.row t y - s.w + 2) (by omega) (by omega)
    omega
  · have := he (count b t y) ha (by omega)
    omega

theorem profile (γ : ℝ) : slabProfile γ b t = slabProfile γ d.row t := by
  funext y
  change rowGas γ (b.p (count b t y)) = rowGas γ (d.state' (count d.row t y))
  congr 1
  unfold state'
  rcases lt_or_ge y (d.x s.k) with h|h
  · obtain ⟨ha,he⟩ := d.cut_before y h
    rw [he]
    rcases ha.eq_or_lt with h|h
    · simp [h,d.left]
    · simp [h]
  · obtain ⟨ha,he⟩ := d.suffix y h
    split_ifs
    · omega
    · rw [show count b t y = s.k+2 by omega,show count d.row t y-s.k = s.w by omega,d.right]
    · exact congrArg b.p (by omega)

theorem state_start {i : ℕ} (h : i ≤ s.k) : d.state' i = b.p i := by
  rcases h.eq_or_lt with h|h
  · simp [state',h,d.left]
  · simp [state',h]

theorem state_end {i : ℕ} (h : s.k+s.w ≤ i) : d.state' i = b.p (i-s.w+2) := by
  unfold state'
  split_ifs
  · omega
  · rw [show i-s.k = s.w by omega,d.right,show i-s.w = s.k by omega]
  · rfl

theorem state_mid {i : ℕ} (ha : s.k ≤ i) (hb : i ≤ s.k+s.w) :
    d.state' i = d.localState (i-s.k) := by
  simp [state',ha.not_gt,hb]

theorem tails : d.row.p 0 = b.p 0 ∧ d.row.p d.row.m = b.p b.m := by
  refine ⟨d.state_start (Nat.zero_le _),?_⟩
  have := d.room
  change d.state' (b.m-2+s.w) = b.p b.m
  rw [d.state_end (by omega),show b.m-2+s.w-s.w+2 = b.m by omega]

/-- Apply a local predicate such as OnRow together with all speed constraints.
Only fronts outside the incident pair and inside the outgoing fan are tested. -/
theorem lift_row (P : SliceFront → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ℝ → Prop)
    (hl : ∀ j : Fin b.m, j.val < s.k →
      P (b.f j) (b.p j.val) (b.p (j.val+1)) (d.velocity j.val))
    (hr : ∀ j : Fin b.m, s.k+2 ≤ j.val →
      P (b.f j) (b.p j.val) (b.p (j.val+1)) (d.velocity (j.val-2+s.w)))
    (hf : ∀ j : Fin s.w, P (d.localFront j) (d.localState j.val)
      (d.localState (j.val+1)) (d.velocity (s.k+j.val))) :
    ∀ i : Fin d.row.m, P (d.row.f i) (d.row.p i.val) (d.row.p (i.val+1)) (d.row.s i) := by
  intro i
  have h := d.room
  have hi : i.val < b.m-2+s.w := i.isLt
  change P (d.front' i) (d.state' i.val) (d.state' (i.val+1)) (d.velocity i.val)
  unfold front'
  split_ifs with h1 h2
  · rw [d.state_start h1.le,d.state_start (by omega)]
    exact hl ⟨i.val,by omega⟩ h1
  · rw [d.state_mid (by omega) h2.le,d.state_mid (by omega) (by omega),
      show i.val+1-s.k = i.val-s.k+1 by omega]
    have hh := hf ⟨i.val-s.k,by omega⟩
    simp only [show s.k+(i.val-s.k) = i.val by omega] at hh
    exact hh
  · rw [d.state_end (by omega),d.state_end (by omega),
      show i.val+1-s.w+2 = i.val-s.w+2+1 by omega]
    have hh := hr ⟨i.val-s.w+2,by omega⟩ (by dsimp; omega)
    simp only [show i.val-s.w+2-2+s.w = i.val by omega] at hh
    exact hh

end Replace
end
end Glass.New12
