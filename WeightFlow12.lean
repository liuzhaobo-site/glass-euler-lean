import Initial12
import PendingWeight12

/-! Exact change of label-based weights along the rows. A sign change
can only affect the same characteristic family. This fact is kept
separate from the jump caused by crossing one physical front. -/
noncomputable section
open Set Real
namespace Glass.MixedGrid12
open New12 Initial12 Evolution12 Evolution12.Run

def chooseSide (first : Bool) (i : Fin 3) (positive : Bool) (j : Fin 4) (left : Bool) : Bool :=
  if j = 3 then false else
  if i.val < j.val then left else
  if j.val < i.val then !left else
  if i = 1 then false else
  if first = positive then !left else left

def rule (first : Bool) (i : Fin 3) (q : ℝ) : Rule where
  eval j _ left := if chooseSide first i (decide (0 < q)) j left then 1 else 0
  bounds j _ left := by split <;> simp

def sideDelta (first : Bool) (i : Fin 3) (q : ℝ) (j : Fin 4) :=
  (rule first i q).eval j none true - (rule first i q).eval j none false

theorem delta_higher (d : Bool) (i : Fin 3) (q : ℝ) (j : Fin 4)
    (hj : j ≠ 3) (h : i.val < j.val) : sideDelta d i q j = 1 := by
  simp [sideDelta,rule,chooseSide,hj,h]

theorem delta_lower (d : Bool) (i : Fin 3) (q : ℝ) (j : Fin 4)
    (h : j.val < i.val) : sideDelta d i q j = -1 := by
  have hj : j ≠ 3 := by omega
  simp [sideDelta,rule,chooseSide,hj,h,h.not_gt]

theorem delta_same (d : Bool) (i : Fin 3) (q : ℝ) (hi : i ≠ 1) :
    sideDelta d i q i.castSucc = if d = decide (0 < q) then -1 else 1 := by
  have hj : i.castSucc ≠ 3 := by fin_cases i <;> decide
  by_cases h : d = decide (0 < q) <;> simp [sideDelta,rule,chooseSide,hj,hi,h]

theorem delta_contact (d : Bool) (q : ℝ) : sideDelta d 1 q 1 = 0 := by
  norm_num [sideDelta,rule,chooseSide]

variable {G H : FrontHistory}
  {ι η : Type} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  {γ X δ C δ' C' S : ℝ} {K : Set Point} {m m' k l : ℕ}
  (a : Run G ι γ X δ C S K m) (b : Run H η γ X δ' C' S K m')

def bank (k l x y : ℕ) (i : Fin 3) (q : ℝ) :=
  a.reserve k x (rule true i q) + b.reserve l y (rule false i q)

theorem bank_bounds (k l x y : ℕ) (i : Fin 3) (q : ℝ) :
    bank a b k l x y i q ∈ Icc 0 (a.total+b.total) :=
  ⟨add_nonneg (a.reserve_bounds _ _ _).1 (b.reserve_bounds _ _ _).1,
    add_le_add (a.reserve_bounds _ _ _).2 (b.reserve_bounds _ _ _).2⟩

theorem bank_left (hk : k ≤ G.N) (l : ℕ) (j : Fin (G.b k).m) (y : ℕ) (i : Fin 3) (q : ℝ) :
    bank a b k l (j.val+1) y i q - bank a b k l j.val y i q =
      size ((G.b k).f j) * sideDelta true i q (family ((G.b k).f j)) := by
  rw [bank,bank,add_sub_add_right_eq_sub]
  exact a.reserve_jump hk j (rule true i q)

theorem bank_right (k : ℕ) (hl : l ≤ H.N) (x : ℕ) (j : Fin (H.b l).m) (i : Fin 3) (q : ℝ) :
    bank a b k l x (j.val+1) i q - bank a b k l x j.val i q =
      size ((H.b l).f j) * sideDelta false i q (family ((H.b l).f j)) := by
  rw [bank,bank,add_sub_add_left_eq_sub]
  exact b.reserve_jump hl j (rule false i q)

theorem bank_sign (k l x y : ℕ) (i : Fin 3) {u v : ℝ} (hs : 0 < u ↔ 0 < v) :
    bank a b k l x y i u = bank a b k l x y i v := by
  simp only [bank,rule,decide_eq_decide.mpr hs]

theorem bank_switch (k l x y : ℕ) (i : Fin 3) (u v : ℝ) :
    |u| * |bank a b k l x y i u - bank a b k l x y i v| ≤
      |u-v| * (a.total+b.total) := by
  by_cases h : 0 < u ↔ 0 < v
  · rw [bank_sign a b k l x y i h,sub_self,abs_zero,mul_zero]
    exact mul_nonneg (abs_nonneg _) (add_nonneg a.total_nonneg b.total_nonneg)
  have hu := bank_bounds a b k l x y i u
  have hv := bank_bounds a b k l x y i v
  have hh : |u| ≤ |u-v| := by
    by_cases h₁ : 0 < u
    · have h₂ : v ≤ 0 := le_of_not_gt (fun h' => h (iff_of_true h₁ h'))
      rw [abs_of_pos h₁,abs_of_pos (by linarith : 0 < u-v)]
      linarith
    have h₂ : 0 < v := lt_of_not_ge (fun h' => h (iff_of_false h₁ (not_lt.mpr h')))
    rw [abs_of_nonpos (le_of_not_gt h₁),abs_of_neg (by linarith : u-v < 0)]
    linarith
  exact mul_le_mul hh (abs_le.mpr ⟨by linarith [hu.1,hv.2],by linarith [hu.2,hv.1]⟩)
    (abs_nonneg _) (abs_nonneg _)

theorem pressure_point (hg : 1 < γ) : Function.Injective (rowGas γ) := by
  let decode := fun u : State => (log (pressure γ u),u 1,entropy γ u)
  have h : Function.LeftInverse decode (rowGas γ) := by
    intro p
    unfold decode rowGas
    rw [gasState_pressure hg,log_exp,gasState_entropy hg]
    rfl
  exact h.injective

include a in
theorem point_event (hg : 1 < γ) (hk : k < G.N) (z : ℝ) :
    (G.b (k+1)).p (rank (slabPos (G.b (k+1)) (G.t (k+1))) z) =
      (G.b k).p (rank (slabPos (G.b k) (G.t (k+1))) z) := by
  exact pressure_point hg (congrFun (a.matchRow k hk).symm z)

abbrev Connector := Point → Point → Fin 3 → ℝ

def density (q : Connector) (κ : ℝ) (k l x y : ℕ) :=
  ∑ i, let u := q ((G.b k).p x) ((H.b l).p y) i
       |u| * (1 + κ * bank a b k l x y i u)

theorem density_bound (q : Connector) {κ : ℝ} (hκ : 0 ≤ κ) (k l x y : ℕ) :
    let A := ∑ i, |q ((G.b k).p x) ((H.b l).p y) i|
    A ≤ density a b q κ k l x y ∧
    density a b q κ k l x y ≤ A * (1 + κ * (a.total+b.total)) := by
  dsimp only [density]
  rw [Finset.sum_mul]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    exact le_mul_of_one_le_right (abs_nonneg _)
      (le_add_of_nonneg_right (mul_nonneg hκ (bank_bounds _ _ _ _ _ _ _ _).1))
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (bank_bounds _ _ _ _ _ _ _ _).2 hκ) _) (abs_nonneg _)

theorem density_left (q : Connector) (hg : 1 < γ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hk : k < G.N) (l y : ℕ) (z : ℝ) :
    density a b q κ (k+1) l (rank (slabPos (G.b (k+1)) (G.t (k+1))) z) y ≤
    density a b q κ k l (rank (slabPos (G.b k) (G.t (k+1))) z) y := by
  dsimp only [density]
  rw [point_event a hg hk z]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_left (a.reserve_event hk z _) _) hκ) _) (abs_nonneg _)

theorem density_right (q : Connector) (hg : 1 < γ) {κ : ℝ} (hκ : 0 ≤ κ)
    (k x : ℕ) (hl : l < H.N) (z : ℝ) :
    density a b q κ k (l+1) x (rank (slabPos (H.b (l+1)) (H.t (l+1))) z) ≤
    density a b q κ k l x (rank (slabPos (H.b l) (H.t (l+1))) z) := by
  dsimp only [density]
  rw [point_event b hg hl z]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_right (b.reserve_event hl z _) _) hκ) _) (abs_nonneg _)

end Glass.MixedGrid12
