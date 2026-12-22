import Pay12
open Finset
noncomputable section
namespace Glass.Interaction12
open Initial12 Evolution12 New12

def rightSum (b : Piece) := ∑ j ∈ range b.n, (b.f j).right

theorem add_right (b c : Piece) : rightSum (b.join c) = rightSum b + rightSum c := by
  unfold rightSum
  change ∑ j ∈ range (b.n+c.n), ((b.join c).f j).right = _
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun j hj => by simp [Piece.join,mem_range.mp hj]
  exact sum_congr rfl fun j _ => by simp [Piece.join]

variable {γ δ : ℝ} {K : Set Point} {p : Point} {A : WaveEvent.Result}
    {F : Fan} {b : Piece} {i : Fin 3} {x : ℝ}

theorem Group.right_sum (h : Group γ δ K p i x b) :
    rightSum b = if i = 2 then x else 0 := by
  by_cases he : i = 2
  · subst i
    rw [ite_eq_left rfl]
    rcases le_total 0 x with hx|hx
    · rw [← abs_of_nonneg hx,← h.mass]
      apply sum_congr rfl
      intro j hj
      obtain ⟨u,hu,_,hn,_⟩ := h.members j (mem_range.mp hj)
      have h₀ : 0 ≤ u := le_of_not_gt fun ht => hx.not_gt (hn.mp ht)
      simp [hu,size,SliceFront.right,SliceFront.physicalMass,SliceFront.extra,abs_of_nonneg h₀]
    · have hneg : x = -b.mass := by rw [h.mass,abs_of_nonpos hx,neg_neg]
      rw [hneg,Piece.mass,← sum_neg_distrib]
      apply sum_congr rfl
      intro j hj
      obtain ⟨u,hu,hp,_,_⟩ := h.members j (mem_range.mp hj)
      have h₀ : u ≤ 0 := le_of_not_gt fun ht => hx.not_gt (hp.mp ht)
      simp [hu,size,SliceFront.right,SliceFront.physicalMass,SliceFront.extra,abs_of_nonpos h₀]
  · rw [ite_eq_right he]
    apply sum_eq_zero
    intro j hj
    obtain ⟨u,hu,_⟩ := h.members j (mem_range.mp hj)
    simp [hu,SliceFront.right,he]

theorem Fan.Realizes.right_sum (h : F.Realizes γ δ K p A) : rightSum F.row = A.1.2.2 := by
  have aux : rightSum F.a = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [h.tail j (mem_range.mp hj)]; rfl
  rw [Fan.row,add_right,add_right,add_right,h.left.right_sum,h.center.right_sum,h.right.right_sum,aux]
  simp

def orientation (f : SliceFront) : ℝ :=
  if family f = 2 then if shock f = some true then -1 else 1 else 0

theorem signed (f : SliceFront) : orientation f * size f = f.right := by
  cases f with
  | auxiliary e => simp [orientation,family,SliceFront.right]
  | wave p i x =>
    fin_cases i <;> simp [orientation,family,shock,size,SliceFront.physicalMass,SliceFront.extra,SliceFront.right]
    split_ifs <;> simp_all [abs_of_neg,abs_of_nonneg]

theorem charge_piece {n k : ℕ} (F : Fin n → SliceFront) (f : SliceFront)
    {a : ℝ} (ha : 0 ≤ a)
    (hb : 0 < a → ∃ j : Fin n, j.val = k ∧ family (F j) = family f ∧ shock (F j) = shock f) :
    (∑ j, orientation (F j) * (if j.val = k then a*size f else 0)) = a*f.right := by
  rcases ha.eq_or_lt with h|h
  · simp [← h]
  obtain ⟨j,hj,hf,hs⟩ := hb h
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · have he : orientation (F j) = orientation f := by simp [orientation,hf,hs]
    rw [ite_eq_left hj,he,← signed f]
    ring
  · intro i _ hi
    rw [ite_eq_right (show i.val ≠ k from fun e => hi (Fin.ext (e.trans hj.symm))),mul_zero]

end Glass.Interaction12

namespace Glass.Inherit12.Transfer
open Initial12 Evolution12 Interaction12 New12
variable {γ δ ε C t : ℝ} {K : Set Point} {b : SlabData} {u v : Fin b.m}
  {hi : Incident b t u v} {h : RowOK γ δ K b} {simple : Bool}
  {U : Update γ δ ε C K simple hi h} (T : Transfer U)

theorem signed_out :
    |U.A.1.2.2 - (T.l * (b.f u).right + T.r * (b.f v).right)| ≤ U.E.charge U.A := by
  have hs : U.A.1.2.2 = ∑ j, orientation (U.d.localFront j) * size (U.d.localFront j) := by
    simp_rw [signed,U.steps]
    rw [← U.fan.right_sum,rightSum,← Fin.sum_univ_eq_sum_range]
    rfl
  rw [hs]
  simp_rw [T.exactSize,mul_add,sum_add_distrib]
  rw [charge_piece _ _ T.hl.1 (fun h => (T.left h).2),
      charge_piece _ _ T.hr.1 (fun h => (T.right h).2),add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans T.cost)
  intro j _
  have ha : |orientation (U.d.localFront j)| ≤ 1 := by
    unfold orientation
    split_ifs <;> norm_num
  rw [abs_mul,abs_of_nonneg (T.nonneg j)]
  exact mul_le_of_le_one_left (T.nonneg j) ha

theorem loss :
    |(1-T.l)*(b.f u).right + (1-T.r)*(b.f v).right| ≤
      2*C*size (b.f u)*size (b.f v) := by
  have hl := h u
  rw [← hi.1] at hl
  obtain ⟨_,_,ha,hb,_⟩ := U.data.data hl (h v)
  have he : U.E.predicted.2.2 = (b.f u).right + (b.f v).right := by
    have hd := U.data
    cases e : U.E with
    | ordinary i j x y m =>
      rw [e] at hd
      obtain ⟨_,p,q,hp,hq⟩ := hd
      rw [hp,hq]
      fin_cases i <;> fin_cases j <;> simp [WaveEvent.predicted,waveSlot,SliceFront.right]
    | crossing z i x =>
      rw [e] at hd
      obtain ⟨hp,q,hq⟩ := hd
      rw [hp,hq]
      fin_cases i <;> simp [WaveEvent.predicted,waveSlot,SliceFront.right]
  have hc := U.solve.2.2.1
  have hd := U.solve.2.2.2
  rw [ha,hb] at hc hd
  have hq : |U.A.1.2.2-U.E.predicted.2.2| ≤ C*size (b.f u)*size (b.f v) :=
    (waveComponent_error (2:Fin 3) _ _).trans hc
  rw [he] at hq
  obtain ⟨h₁,h₂⟩ := abs_le.mp hq
  obtain ⟨h₃,h₄⟩ := abs_le.mp (T.signed_out.trans hd)
  rw [abs_le]
  constructor <;> linarith
end Glass.Inherit12.Transfer

