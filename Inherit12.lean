import Interaction12
import Next.StepGrowth

/-! §4. Sign-preserving inheritance at a real binary Euler update.
A retained input occupies one slot, even when new fans are subdivided.
The fractions are uniform among the cohorts at the input site. -/
noncomputable section
open Set Real
namespace Glass.Inherit12
open Initial12 New12 Evolution12 Interaction12

variable {γ δ C ε t x y z : ℝ} {K : Set Point} {p q r : Point}
  {i j : Fin 3} {A : WaveEvent.Result} {E : WaveEvent} {F : Fan}

def Same (x z : ℝ) : Prop := (0 < x ∧ 0 < z) ∨ (x < 0 ∧ z < 0)

def available (x z : ℝ) := if 0 < z then max x 0 else max (-x) 0
def takeL (x z : ℝ) := min (available x z) |z|
def takeR (x y z : ℝ) := min (available y z) (|z|-takeL x z)

theorem avail (x z : ℝ) : available x z ∈ Icc (0:ℝ) |x| := by
  unfold available
  split
  · exact ⟨le_max_right _ _,max_le (le_abs_self _) (abs_nonneg _)⟩
  exact ⟨le_max_right _ _,max_le (neg_le_abs _) (abs_nonneg _)⟩

theorem left (x z : ℝ) : takeL x z ∈ Icc (0:ℝ) |x| :=
  ⟨le_min (avail x z).1 (abs_nonneg _),(min_le_left _ _).trans (avail x z).2⟩

theorem right (x y z : ℝ) : takeR x y z ∈ Icc (0:ℝ) |y| :=
  ⟨le_min (avail y z).1 (sub_nonneg.mpr (min_le_right _ _)),
    (min_le_left _ _).trans (avail y z).2⟩

theorem left_sign (h : 0 < takeL x z) : Same x z := by
  obtain ⟨hx,hz⟩ := lt_min_iff.mp h
  unfold available at hx
  split at hx
  · exact Or.inl ⟨(lt_max_iff.mp hx).resolve_right (lt_irrefl _),‹_›⟩
  exact Or.inr ⟨neg_pos.mp ((lt_max_iff.mp hx).resolve_right (lt_irrefl _)),
    lt_of_le_of_ne (le_of_not_gt ‹_›) (abs_pos.mp hz)⟩

theorem right_sign (h : 0 < takeR x y z) : Same y z := by
  obtain ⟨hy,hz⟩ := lt_min_iff.mp h
  exact left_sign (lt_min hy ((left x z).1.trans_lt (sub_pos.mp hz)))

theorem split_sum (x y z : ℝ) :
    takeL x z + takeR x y z = |z|-familyBirth x y z := by
  have he : takeL x z + takeR x y z = min |z| (available x z + available y z) := by
    unfold takeR
    rw [← min_add_add_left,add_sub_cancel]
    unfold takeL
    rw [← min_add_add_right,min_assoc]
    have hh := le_add_of_nonneg_right (a := |z|) (avail y z).1
    rw [min_eq_right hh,min_comm]
  rw [he,familyBirth]
  by_cases hz : 0 < z
  · rw [positiveBirth_zero _ _ (neg_nonpos.mpr hz.le),add_zero]
    simp [positiveBirth,available,hz,max_eq_left hz.le,abs_of_pos hz]
  rw [positiveBirth_zero _ _ (le_of_not_gt hz),zero_add]
  have hn := neg_nonneg.mpr (le_of_not_gt hz)
  simp [positiveBirth,available,hz,max_eq_left hn,abs_of_nonpos (le_of_not_gt hz)]

def lhs (i : Fin 3) (x : ℝ) (a : Point) (k : Fin 3) :=
  takeL (waveComponent k (waveSlot i x)) (waveComponent k a)

def rhs (i j : Fin 3) (x y : ℝ) (a : Point) (k : Fin 3) :=
  takeR (waveComponent k (waveSlot i x)) (waveComponent k (waveSlot j y)) (waveComponent k a)

theorem lhs_only (k : Fin 3) (a : Point) :
    lhs i x a k = if k = i then lhs i x a i else 0 := by
  by_cases h : k = i
  · simp [h]
  rw [ite_eq_right h,lhs,waveComponent_slot,ite_eq_right h]
  exact le_antisymm (by simpa using (left 0 (waveComponent k a)).2) (left _ _).1

theorem rhs_only (k : Fin 3) (a : Point) :
    rhs i j x y a k = if k = j then rhs i j x y a j else 0 := by
  by_cases h : k = j
  · simp [h]
  rw [ite_eq_right h,rhs,waveComponent_slot k j,ite_eq_right h]
  exact le_antisymm (by simpa using (right (waveComponent k (waveSlot i x)) 0
    (waveComponent k a)).2) (right _ _ _).1

theorem exact_split (i j : Fin 3) (x y : ℝ) (a : Point) :
    lhs i x a i + rhs i j x y a j =
      |a.1|+|a.2.1|+|a.2.2|-strengthMass i j x y a := by
  let L := lhs i x a
  let R := rhs i j x y a
  have hL : ∑ k, L k = L i := by
    rw [Finset.sum_eq_single i]
    · intro k _ hk
      exact (lhs_only k a).trans (ite_eq_right hk)
    simp
  have hR : ∑ k, R k = R j := by
    rw [Finset.sum_eq_single j]
    · intro k _ hk
      exact (rhs_only k a).trans (ite_eq_right hk)
    simp
  have he : lhs i x a i + rhs i j x y a j = ∑ k, (L k+R k) := by
    rw [Finset.sum_add_distrib,hL,hR]
  rw [he,Fin.sum_univ_three]
  simp only [L,R,lhs,rhs,split_sum,strengthMass]
  norm_num [waveComponent]
  ring

theorem family_cap (i j k : Fin 3) (x y : ℝ) (a : Point) :
    (if k = i then lhs i x a i else 0) + (if k = j then rhs i j x y a j else 0) ≤
      |waveComponent k a| := by
  rw [← lhs_only,← rhs_only,lhs,rhs,split_sum]
  exact sub_le_self _ (familyBirth_nonneg _ _ _)

def Room (C δ : ℝ) (l : SliceFront) (w : ℝ) : Prop :=
  ∀ p i x, l = .wave p i x → 0 < x → i ≠ 1 → x*(1+C*w) ≤ δ

def Keeps (F : Fan) (l r : SliceFront) (L R : ℝ) : Prop :=
  L ∈ Icc 0 (size l) ∧ (0 < L →
    let k := F.slot (family l)
    k < F.row.n ∧ family (F.row.f k) = family l ∧ shock (F.row.f k) = shock l ∧
      L + (if family l = family r then R else 0) ≤ size (F.row.f k))

theorem physical_keep {p₀ : Point} {l : SliceFront} {L R : ℝ}
    (hf : F.Realizes γ δ K p₀ A)
    (h : L ∈ Icc 0 |x|) (hs : 0 < L → Same x (waveComponent i A.1))
    (hb : 0 < L → waveComponent i A.1 ≤ δ ∨ i = 1)
    (hm : L + (if i.castSucc = family l then R else 0) ≤ |waveComponent i A.1|) :
    Keeps F (.wave p i x) l L R := by
  refine ⟨by simpa [size,SliceFront.physicalMass,SliceFront.extra] using h,?_⟩
  intro hl
  have hz : waveComponent i A.1 ≠ 0 := by
    rcases hs hl with hh|hh
    · exact hh.2.ne'
    exact hh.2.ne
  obtain ⟨hk,q,hq⟩ := hf.single_at i hz (hb hl)
  simp only [family,hq,size,SliceFront.physicalMass,SliceFront.extra,add_zero]
  refine ⟨hk,trivial,?_,hm⟩
  rcases hs hl with hh|hh
  · simp [shock,hh.1.le,hh.2.le]
  simp [shock,hh.1.not_ge,hh.2.not_ge]

theorem sign_meeting {s v : ℝ} (hl : Legal γ δ K (.wave p i x) p q s)
    (hr : Legal γ δ K (.wave q j y) q r v) (hm : v < s) (hij : i = j)
    (hx : 0 < x) : y ≤ 0 := by
  subst j
  by_cases hi : i = 1
  · subst i
    exact False.elim (hm.not_ge ((hl.2.2.1.2.1 rfl).trans (hr.2.2.1.2.1 rfl).symm).le)
  by_contra! hy
  have h₁ := hl.1.2.2.2.2.2
  have h₂ := hr.1.2.2.2.2.2
  rw [ite_eq_right (not_or.mpr ⟨hx.not_ge,hi⟩)] at h₁
  rw [ite_eq_right (not_or.mpr ⟨hy.not_ge,hi⟩),hl.1.2.1] at h₂
  exact hm.not_ge (positive_order h₁.2.1 h₂.2.1 hx hy)


def Split (F : Fan) (l r : SliceFront) (B : ℝ) : Prop :=
  ∃ L R, Keeps F l r L R ∧ Keeps F r l R L ∧ F.row.mass - (L+R) ≤ B

theorem ordinary {s v : ℝ} {simple : Bool}
    (h : WaveEvent.Solves γ C p (.ordinary i j x y simple) A)
    (hf : F.Realizes γ δ K p A)
    (hl : Legal γ δ K (.wave p i x) p q s)
    (hr : Legal γ δ K (.wave q j y) q r v) (hm : v < s)
    (hc : 0 ≤ C) (hδ : 0 < δ)
    (hx : 0 < x → i ≠ 1 → x*(1+C*|y|) ≤ δ)
    (hy : 0 < y → j ≠ 1 → y*(1+C*|x|) ≤ δ) :
    Split F (.wave p i x) (.wave q j y) (strengthMass i j x y A.1 + ‖A.2‖) := by
  have hij := sign_meeting hl hr hm
  have ha : ‖A.1 - (waveSlot i x + waveSlot j y)‖ ≤ C*|x| * |y| := h.2.2.1
  let L := lhs i x A.1 i
  let R := rhs i j x y A.1 j
  have hL : L = takeL x (waveComponent i A.1) := by simp [L,lhs,waveComponent_slot]
  have hR : R = takeR (waveComponent j (waveSlot i x)) y (waveComponent j A.1) := by
    simp [R,rhs,waveComponent_slot]
  have hls (h' : 0 < L) : Same x (waveComponent i A.1) :=
    left_sign (hL ▸ h')
  have hrs (h' : 0 < R) : Same y (waveComponent j A.1) :=
    right_sign (hR ▸ h' : 0 < takeR (waveComponent j (waveSlot i x)) y (waveComponent j A.1))
  refine ⟨L,R,?_,?_,?_⟩
  · refine physical_keep hf (by rw [hL]; exact left _ _) hls ?_ ?_
    · intro h'
      by_cases hi : i = 1
      · exact Or.inr hi
      rcases hls h' with hu|hu
      · exact Or.inl ((le_max_left _ _).trans ((continuing_step i j hu.1
          (fun e => hij e hu.1) hc ha).trans (hx hu.1 hi)))
      exact Or.inl (hu.2.trans hδ).le
    simpa [family,L,R] using family_cap i j i x y A.1
  · refine physical_keep hf (by rw [hR]; exact right _ _ _) hrs ?_ ?_
    · intro h'
      by_cases hj : j = 1
      · exact Or.inr hj
      rcases hrs h' with hu|hu
      · exact Or.inl ((le_max_left _ _).trans ((continuing_step_right i j hu.1
          (fun e => le_of_not_gt fun hx' => hu.1.not_ge (hij e hx')) hc ha).trans (hy hu.1 hj)))
      exact Or.inl (hu.2.trans hδ).le
    rw [add_comm]
    simpa [family,L,R] using family_cap i j j x y A.1
  unfold L R
  rw [hf.mass,exact_split]
  linarith

theorem crossing {s : ℝ} {e : Point}
    (h : WaveEvent.Solves γ C p (.crossing e i x) A)
    (hf : F.Realizes γ δ K p A)
    (hr : Legal γ δ K (.wave q i x) q r s) (hδ : 0 < δ) :
    Split F (.auxiliary e) (.wave q i x) ‖A.2-e‖ := by
  have ha : A.1 = waveSlot i x := h.2.1
  have hx : waveComponent i A.1 = x := by simp [ha,waveComponent_slot]
  have hi : i.castSucc ≠ 3 := by fin_cases i <;> decide
  let L := min ‖e‖ ‖A.2‖
  refine ⟨L,|x|,?_,?_,?_⟩
  · have hn : 0 ≤ L := le_min (norm_nonneg _) (norm_nonneg _)
    refine ⟨⟨hn,by simp [L,size,SliceFront.physicalMass,SliceFront.extra]⟩,?_⟩
    intro h'
    have h₁ : 0 < F.a.n := by
      by_contra! hu
      have hz := hf.cost
      rw [Piece.mass,Nat.eq_zero_of_le_zero hu,Finset.range_zero,Finset.sum_empty] at hz
      exact (lt_min_iff.mp h').2.ne hz
    obtain ⟨hb,he⟩ := F.block_at 3 (j := 0) h₁
    have he' : F.row.f (F.slot 3) = .auxiliary A.2 := he.trans (hf.tail 0 h₁)
    change F.slot 3 < F.row.n ∧ _
    refine ⟨hb,?_⟩
    simp [family,he',shock,Ne.symm hi,size,SliceFront.physicalMass,SliceFront.extra,L]
  · refine physical_keep hf ⟨abs_nonneg _,le_rfl⟩ ?_ ?_ ?_
    · intro h'
      rw [hx]
      rcases lt_or_gt_of_ne (abs_pos.mp h') with hn|hn
      · exact Or.inr ⟨hn,hn⟩
      exact Or.inl ⟨hn,hn⟩
    · intro _
      rw [hx]
      by_cases h : x ≤ 0 ∨ i = 1
      · exact h.imp_left (fun hx => hx.trans hδ.le)
      have h₁ := hr.1.2.2.2.2.2
      rw [ite_eq_right h] at h₁
      exact Or.inl h₁.1
    simp [hx,family,hi]
  have hv : |A.1.1|+|A.1.2.1|+|A.1.2.2| = |x| := by
    rw [ha]
    fin_cases i <;> simp [waveSlot]
  rw [hf.mass,hv]
  unfold L
  rcases le_total ‖e‖ ‖A.2‖ with hle|hle
  · rw [min_eq_left hle]
    linarith only [norm_le_norm_sub_add A.2 e]
  rw [min_eq_right hle]
  linarith only [norm_nonneg (A.2-e)]

theorem split_input {simple : Bool} {s v : ℝ} {l a : SliceFront}
    (h : WaveEvent.Solves γ C p E A) (hd : Input simple l a E)
    (hf : F.Realizes γ δ K p A)
    (hl : Legal γ δ K l p q s) (hr : Legal γ δ K a q r v) (hm : v < s)
    (hc : 0 ≤ C) (hδ : 0 < δ)
    (hx : Room C δ l (size a)) (hy : Room C δ a (size l)) :
    Split F l a (E.charge A) := by
  cases E with
  | ordinary i j x y m =>
    obtain ⟨_,p',q',rfl,rfl⟩ := hd
    have hp : p' = p := hl.1.1
    have hq : q' = q := hr.1.1
    subst p' q'
    apply ordinary h hf hl hr hm hc hδ
    · simpa [size,SliceFront.physicalMass,SliceFront.extra] using hx _ _ _ rfl
    simpa [size,SliceFront.physicalMass,SliceFront.extra] using hy _ _ _ rfl
  | crossing e i x =>
    obtain ⟨rfl,q',rfl⟩ := hd
    have hq : q' = q := hr.1.1
    subst q'
    exact crossing h hf hr hδ


variable {l a : SliceFront} {L R : ℝ}

def credit (F : Fan) (l : SliceFront) (L : ℝ) (j : ℕ) :=
  if j = F.slot (family l) then L else 0

theorem credit_sum (hl : Keeps F l a L R) :
    (∑ j ∈ Finset.range F.row.n, credit F l L j) = L := by
  rcases hl.1.1.eq_or_lt with h|h
  · simp [credit,← h]
  simp [credit,(hl.2 h).1]

theorem credit_le (hl : Keeps F l a L R) (hr : Keeps F a l R L)
    (j : ℕ) : credit F l L j + credit F a R j ≤ size (F.row.f j) := by
  have aux {l a : SliceFront} {L R : ℝ}
      (hl : Keeps F l a L R) (hr : Keeps F a l R L)
      (hx : 0 < credit F l L j) : credit F l L j + credit F a R j ≤ size (F.row.f j) := by
    unfold credit at hx
    split at hx
    case isFalse => exact False.elim (lt_irrefl _ hx)
    rename_i hj
    subst j
    have hb := hl.2 hx
    rw [credit,ite_eq_left rfl,credit]
    by_cases he : family l = family a
    · simpa only [he,ite_true] using hb.2.2.2
    have hz : (if F.slot (family l) = F.slot (family a) then R else 0) = 0 := by
      split
      · rename_i h'
        rcases hr.1.1.eq_or_lt with hh|hh
        · exact hh.symm
        have e := (hr.2 hh).2.1
        rw [← h'] at e
        exact False.elim (he (hb.2.1.symm.trans e))
      exact rfl
    rw [hz]
    simpa only [ite_eq_right he] using hb.2.2.2
  by_cases hL : 0 < credit F l L j
  · exact aux hl hr hL
  by_cases hR : 0 < credit F a R j
  · rw [add_comm]
    exact aux hr hl hR
  exact (add_nonpos (le_of_not_gt hL) (le_of_not_gt hR)).trans (sizes _).1

def rest (F : Fan) (l a : SliceFront) (L R : ℝ) (j : ℕ) :=
  size (F.row.f j) - (credit F l L j + credit F a R j)

theorem rest_sum (hl : Keeps F l a L R) (hr : Keeps F a l R L) :
    (∑ j ∈ Finset.range F.row.n, rest F l a L R j) = F.row.mass - (L+R) := by
  simp only [rest,Finset.sum_sub_distrib,Finset.sum_add_distrib,credit_sum hl,
    credit_sum hr,Piece.mass]

variable {b : SlabData} {u v : Fin b.m} {hi : Incident b t u v}
  {h : RowOK γ δ K b} {simple : Bool}

/-- A single fraction acts on all cohorts at the input site.
The outgoing row can be empty after complete cancellation. -/
structure Transfer (U : Update γ δ ε C K simple hi h) where
  l : ℝ
  r : ℝ
  fresh : Fin (splice hi h U.F).w → ℝ
  hl : l ∈ Icc (0:ℝ) 1
  hr : r ∈ Icc (0:ℝ) 1
  left : 0 < l → (splice hi h U.F).fits u.val ∧
    ∃ j : Fin (splice hi h U.F).w, j.val = (splice hi h U.F).left ∧
      family (U.d.localFront j) = family (b.f u) ∧ shock (U.d.localFront j) = shock (b.f u)
  right : 0 < r → (splice hi h U.F).fits v.val ∧
    ∃ j : Fin (splice hi h U.F).w, j.val = (splice hi h U.F).right ∧
      family (U.d.localFront j) = family (b.f v) ∧ shock (U.d.localFront j) = shock (b.f v)
  exactSize : ∀ j, size (U.d.localFront j) =
    (if j.val = (splice hi h U.F).left then l*size (b.f u) else 0) +
    (if j.val = (splice hi h U.F).right then r*size (b.f v) else 0) + fresh j
  nonneg : ∀ j, 0 ≤ fresh j
  cost : (∑ j, fresh j) ≤ U.E.charge U.A

variable (U : Update γ δ ε C K simple hi h)

theorem transfer_of_split (hh : Split U.F (b.f u) (b.f v) (U.E.charge U.A)) :
    Nonempty (Transfer U) := by
  obtain ⟨L,R,hl,hr,hc⟩ := hh
  have hu := (h u).2.2.2
  have hv := (h v).2.2.2
  refine ⟨⟨L/size (b.f u),R/size (b.f v),
    fun j => rest U.F (b.f u) (b.f v) L R j.val,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact ⟨div_nonneg hl.1.1 hu.le,(div_le_one hu).mpr hl.1.2⟩
  · exact ⟨div_nonneg hr.1.1 hv.le,(div_le_one hv).mpr hr.1.2⟩
  · intro hh
    obtain ⟨hk,hf,hs,_⟩ := hl.2 ((div_pos_iff_of_pos_right hu).mp hh)
    have hk' : (splice hi h U.F).left < (splice hi h U.F).w := hk
    refine ⟨⟨fun _ => hk',fun hh => ?_⟩,⟨_,hk'⟩,rfl,?_⟩
    · change u.val = u.val+1 at hh
      omega
    rw [U.steps]
    exact ⟨hf,hs⟩
  · intro hh
    obtain ⟨hk,hf,hs,_⟩ := hr.2 ((div_pos_iff_of_pos_right hv).mp hh)
    have hk' : (splice hi h U.F).right < (splice hi h U.F).w := hk
    refine ⟨⟨fun hh => ?_,fun _ => hk'⟩,⟨_,hk'⟩,rfl,?_⟩
    · change v.val = u.val at hh
      have hj := hi.1
      omega
    rw [U.steps]
    exact ⟨hf,hs⟩
  · intro j
    rw [U.steps,div_mul_cancel₀ _ hu.ne',div_mul_cancel₀ _ hv.ne']
    exact (add_sub_cancel _ _).symm
  · intro j
    exact sub_nonneg.mpr (credit_le hl hr j.val)
  · change (∑ j : Fin U.F.row.n, rest U.F (b.f u) (b.f v) L R j.val) ≤ _
    rw [Fin.sum_univ_eq_sum_range (rest U.F (b.f u) (b.f v) L R),rest_sum hl hr]
    exact hc

/-- Growth allowance applies only to positive continuing acoustic waves. -/
theorem transfer (hC : 0 ≤ C) (hδ : 0 < δ)
    (hl : Room C δ (b.f u) (size (b.f v))) (hr : Room C δ (b.f v) (size (b.f u))) :
    Nonempty (Transfer U) := by
  have hu := h u
  rw [← hi.1] at hu
  exact transfer_of_split U
    (split_input U.solve U.data U.fan hu (h v) hi.2.2 hC hδ hl hr)

theorem Transfer.bilinear (T : Transfer U) :
    (∑ j, T.fresh j) ≤ C*size (b.f u)*size (b.f v) := T.cost.trans U.paid.2.2


/- A label on a continuing positive wave traces the whole strength
of that wave from its creation, not just the weight of the label. -/
variable {G : FrontHistory} {ι : Type} [Fintype ι] [DecidableEq ι]
  {X D S : ℝ} {m : ℕ}

def Origin (H : Run G ι γ X δ C S K m) (d : ℝ) : Prop :=
  ∃ (i : ι) (a : ℕ) (s : ℕ → ℝ), a ≤ G.N ∧ s G.N = d ∧ s a ∈ Icc (0:ℝ) (δ/4) ∧
    (∀ n ∈ Finset.Ico a G.N, i ∈ H.tr.L n ∨ i ∈ H.tr.R n →
      s (n+1) ≤ s n * (1+C*(∑ j ∈ MeetingOrder.opposite H.tr.L H.tr.R i n, H.w j))) ∧
    (∀ n ∈ Finset.Ico a G.N, i ∉ H.tr.L n → i ∉ H.tr.R n → s (n+1) ≤ s n)

def Traced (H : Run G ι γ X δ C S K m) (f : SliceFront) : Prop :=
  ∀ p i d, f = .wave p i d → 0 < d → i ≠ 1 → Origin H d

theorem Origin.half {H : Run G ι γ X δ C S K m} {d : ℝ} (ho : Origin H d) :
    d ≤ δ/2 := by
  obtain ⟨i,a,s,ha,hd,h₀,hstep,hquiet⟩ := ho
  have hm := (H.tr.order.cutoff_mass H.w H.gen H.nonneg H.coeff H.small
    H.born H.zero H.cost H.growth).1
  have hc : C*(∑ j, H.w j) ≤ 1/4 := by
    linarith only [H.small,mul_le_mul_of_nonneg_left hm H.coeff]
  have hex : exp (C*(∑ j, H.w j)) ≤ 2 := by
    have hi := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at hi
    have hlog : C*(∑ j, H.w j) ≤ Real.log 2 := by linarith only [hc,hi]
    exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (by norm_num))
  have hg := H.tr.order.step_growth_all i H.w s ha le_rfl H.nonneg H.coeff
    h₀.1 hstep hquiet
  rw [hd] at hg
  exact hg.trans ((mul_le_mul_of_nonneg_left hex h₀.1).trans (by linarith only [h₀.2]))

theorem room_of_trace (H : Run G ι γ X δ C S K m) (f : SliceFront)
    (j : Fin (G.b G.N).m) (ht : Traced H f) :
    Room C δ f (size ((G.b G.N).f j)) := by
  intro p i d he hd hi
  have h₀ := (ht p i d he hd hi).half
  have hm : size ((G.b G.N).f j) ≤ H.total :=
    (Finset.single_le_sum (f := fun k => size ((G.b G.N).f k)) (fun _ _ => (sizes _).1)
      (Finset.mem_univ j)).trans (H.mass_bounds G.N le_rfl).1
  have hc : C*size ((G.b G.N).f j) ≤ 1/4 := by
    unfold Run.total at hm
    linarith only [H.small,mul_le_mul_of_nonneg_left hm H.coeff]
  linarith only [h₀,hd,mul_le_mul_of_nonneg_left hc hd.le]

/-- In a history begun with quarter-mesh fans, the growth per event
does not require an extra margin assumption if the continuing positive
waves have their multiplicative traces. -/
theorem transfer_traced (H : Run G ι γ X δ C S K m) {i j : Fin (G.b G.N).m}
    {incident : Incident (G.b G.N) t i j} {ok : RowOK γ δ K (G.b G.N)}
    (up : Update γ δ ε C K simple incident ok) (hδ : 0 < δ)
    (hl : Traced H ((G.b G.N).f i)) (hr : Traced H ((G.b G.N).f j)) :
    Nonempty (Transfer up) :=
  transfer up H.coeff hδ (room_of_trace H _ j hl) (room_of_trace H _ i hr)

end Glass.Inherit12

