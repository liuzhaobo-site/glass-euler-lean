import GraphStops12
import SlantGain12

/-! Entropy accounting on a transverse graph. The spatial scale L of the
observation window is independent of the support bound X at launch. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace Glass.Evolution12.Run.Graph
open New12
open Slant (Steps contact)
variable {G : FrontHistory} {ι : Type} [Fintype ι] [DecidableEq ι]
  {γ κ X L δ C S D A V M B : ℝ} {K : Set (ℝ × ℝ × ℝ)} {m : ℕ}
  {r : Run G ι γ X δ C S K m} {u : Path} {p : State} {Γ : ℝ → ℝ}
variable (Z : Stops G γ Γ)

namespace Stops

def frozen : ℕ → Steps
  | 0 => ⟨0,Fin.elim0,Fin.elim0⟩
  | k+1 => ((frozen k).add (Steps.row γ (Z.finish k) (G.b k).f)).add
      (Steps.row γ (slabPos (G.b k) (G.t (k+1))) (G.b k).f).neg

theorem frozen_succ (k : ℕ) (x : ℝ) :
    (Z.frozen (k+1)).value x = (Z.frozen k).value x +
      entropyTail γ (Z.finish k) (G.b k).f x -
      entropyTail γ (slabPos (G.b k) (G.t (k+1))) (G.b k).f x := by
  rw [frozen,Steps.value_add,Steps.value_add,Steps.value_neg,sub_eq_add_neg]
  rfl

def update (G : FrontHistory) (γ : ℝ) (Γ : ℝ → ℝ) (k : ℕ) (i : Fin (G.b k).m) : SliceFront :=
  if alive G γ Γ k i then (G.b k).f i else contact (((G.b k).f i).deltaState γ).2.2

def join (k : ℕ) (x : Fin (G.b k).m → ℝ) := Fin.append x (Z.frozen k).x
def entry (k : ℕ) :=
  Fin.append (update G γ Γ k) (fun i => contact ((Z.frozen k).w i))

theorem join_tail (k : ℕ) (x : Fin (G.b k).m → ℝ) (y : ℝ) :
    entropyTail γ (Z.join k x) (Z.entry k) y =
      entropyTail γ x (G.b k).f y + (Z.frozen k).value y := by
  have he (i) : ((update G γ Γ k i).deltaState γ).2.2 = (((G.b k).f i).deltaState γ).2.2 := by
    unfold update
    split <;> simp
  simp [entropyTail,Steps.value,leftTailSum,join,entry,Fin.sum_univ_add,he]

theorem extra (k : ℕ) : (∑ i, (Z.entry k i).extra) ≤ ∑ i, ((G.b k).f i).extra := by
  have hn (w : ℝ) : (contact w).extra = 0 := rfl
  simp only [entry,Fin.sum_univ_add,Fin.append_left,Fin.append_right,hn,
    Finset.sum_const_zero,add_zero]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold update
  split
  · exact le_rfl
  · rw [hn]
    cases (G.b k).f i <;> simp [SliceFront.extra]

abbrev rows (L : ℝ) (p : State) (u : Path) : EntropyRows where
  N := G.N+1
  t := G.t
  m := fun k => (G.b k).m+(Z.frozen k).n
  x := fun k i => Z.join k (slabPos (G.b k) (G.t k)) i / L
  y := fun k i => Z.join k (Z.finish k) i / L
  f := Z.entry
  S := fun k x => entropy γ (u (G.t k) (L*x)) - entropy γ p + (Z.frozen k).value (L*x)

theorem travel (hS : 0 ≤ S) (he : G.Evolves γ δ M B S K p u) (k : ℕ) (hk : k ≤ G.N) :
    ∀ j : Fin ((G.b k).m+(Z.frozen k).n),
      let x := Z.join k (slabPos (G.b k) (G.t k)) j
      let y := Z.join k (Z.finish k) j
      (Z.entry k j).Moves x y ∧ |x-y| ≤ S*(G.t (k+1)-G.t k) := by
  have ht : G.t k ≤ G.t (k+1) := he.2.1 (mem_Iic.mpr (by omega))
    (mem_Iic.mpr (by omega)) (by omega)
  have hs := mul_nonneg hS (sub_nonneg.mpr ht)
  intro j
  cases j using Fin.addCases with
  | left i =>
    simp only [join,entry,Fin.append_left]
    have h₀ := Z.valid k hk i
    obtain ⟨hv,hm⟩ := (he.2.2.2.2 k hk).2.2.2.2.2.2
    have h := scaled_flight (G.b k) i zero_lt_one h₀.1 (hv i) (hm i)
    simp only [div_one] at h
    refine ⟨?_,h.2.trans (mul_le_mul_of_nonneg_left (sub_le_sub h₀.2 le_rfl) hS)⟩
    unfold update
    split
    · exact h.1
    · rename_i hi
      simp [contact,SliceFront.Moves,finish,Z.early k hk i hi]
  | right i =>
    simp [join,entry,contact,SliceFront.Moves,hs]


theorem tail (hg : 1 < γ) (he : G.Evolves γ δ M B S K p u)
    {k : ℕ} (hk : k ≤ G.N) {s : ℝ} (hs : s ∈ Icc (G.t k) (G.t (k+1))) (x : ℝ) :
    entropyTail γ (slabPos (G.b k) s) (G.b k).f x = entropy γ (u s x)-entropy γ p := by
  obtain ⟨hm,hf,_,_,hp,ht,_⟩ := he.2.2.2.2 k hk
  rw [(hm _ hs).2,← hp]
  exact ((slab_sound hg (hm _ hs).1 hf ht).2 x).2

theorem rescaled_tail (hL : 0 < L) {n : ℕ} (x : Fin n → ℝ) (f : Fin n → SliceFront) (y : ℝ) :
    entropyTail γ (fun i => x i / L) f y = entropyTail γ x f (L*y) := by
  simp only [entropyTail,leftTailSum,div_le_iff₀' hL]

theorem valid_rows (hg : 1 < γ) (hS : 0 ≤ S) (hL : 0 < L)
    (he : G.Evolves γ δ M B S K p u) : (Z.rows L p u).Valid γ 8 (S/L) B := by
  unfold EntropyRows.Valid
  simp only [rows]
  refine ⟨he.2.1,by rw [he.2.2.1,he.2.2.2.1,sub_zero],?_,?_,?_,fun k hk =>
    (Z.extra k).trans (he.2.2.2.2 k (Nat.le_of_lt_succ hk)).2.2.2.1,?_⟩
  · intro k hk i
    have hm := (Z.travel hS he k (Nat.le_of_lt_succ hk) i).1
    generalize Z.entry k i = F at hm ⊢
    cases F with
    | auxiliary => exact div_le_div_of_nonneg_right hm hL.le
    | wave p j σ =>
      simp only [SliceFront.Moves] at hm ⊢
      split_ifs at hm ⊢
      · exact div_le_div_of_nonneg_right hm hL.le
      · rw [hm]
      · exact div_le_div_of_nonneg_right hm hL.le
  · intro k hk
    have ht : G.t k ≤ G.t (k+1) := he.2.1 (mem_Iic.mpr (by omega))
      (mem_Iic.mpr (by omega)) (by omega)
    filter_upwards with x
    rw [rescaled_tail hL,Z.join_tail,tail hg he (Nat.le_of_lt_succ hk) ⟨le_rfl,ht⟩]
  · intro k hk
    have ht : G.t k ≤ G.t (k+1) := he.2.1 (mem_Iic.mpr (by omega))
      (mem_Iic.mpr (by omega)) (by omega)
    filter_upwards with x
    rw [rescaled_tail hL,Z.join_tail,Z.frozen_succ,tail hg he (Nat.le_of_lt_succ hk) ⟨ht,le_rfl⟩]
    ring
  · intro k hk i
    rw [← sub_div,abs_div,abs_of_pos hL,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (Z.travel hS he k (Nat.le_of_lt_succ hk) i).2 hL.le

end Stops
end Glass.Evolution12.Run.Graph
