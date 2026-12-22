import GraphAtoms12
import GraphStops12

/-! Projection onto an arbitrary transverse graph. All crossings at an
interior face belong to the following slab. At the final face they belong
to the last slab. Multiple spatial components require no sorting. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace Glass.Evolution12.Run.Graph
open New12
variable {G : FrontHistory} {γ κ X L δ C S D A V M B : ℝ} {K : Set (ℝ × ℝ × ℝ)}
  {u : Path} {p : State} {Γ : ℝ → ℝ} {Z : Stops G γ Γ}

abbrev Edge (G : FrontHistory) := Σ k : Fin (G.N+1), Fin (G.b k.val).m

def across (G : FrontHistory) (Γ : ℝ → ℝ) (k : ℕ) (i : Fin (G.b k).m) : Prop :=
  G.t k ≤ Γ (slabPos (G.b k) (G.t k) i) ∧
  ¬ (k < G.N ∧ G.t (k+1) ≤ Γ (slabPos (G.b k) (G.t (k+1)) i))

instance (G : FrontHistory) (Γ : ℝ → ℝ) (k : ℕ) (i : Fin (G.b k).m) :
    Decidable (across G Γ k i) := by unfold across; infer_instance

def source (G : FrontHistory) (Γ : ℝ → ℝ) (j : Edge G) : SliceFront :=
  if across G Γ j.1 j.2 then (G.b j.1).f j.2 else .auxiliary 0

def Stops.place (Z : Stops G γ Γ) (j : Edge G) := Z.finish j.1 j.2

def carried (G : FrontHistory) (Γ : ℝ → ℝ)
    (w : ∀ k, Fin (G.b k).m → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ i : Fin (G.b k).m, if k ≤ G.N ∧ G.t k ≤ Γ (slabPos (G.b k) (G.t k) i) ∧
     slabPos (G.b k) (G.t k) i ≤ x then w k i else 0

variable {w : ∀ k, Fin (G.b k).m → ℝ} {F : ℝ → ℝ → ℝ}

def Represents (G : FrontHistory) (w : ∀ k, Fin (G.b k).m → ℝ) (F : ℝ → ℝ → ℝ) :=
  ∀ k ≤ G.N, ∀ t ∈ Icc (G.t k) (G.t (k+1)), ∀ x,
    leftTailSum (slabPos (G.b k) t) (w k) x = F t x

theorem Represents.next (hr : Represents G w F) (ht : MonotoneOn G.t (Iic (G.N+1)))
    {k : ℕ} (hk : k ≤ G.N) (x : ℝ) :
    carried G Γ w (k+1) x =
    ∑ i : Fin (G.b k).m, if k < G.N ∧ G.t (k+1) ≤ Γ (slabPos (G.b k) (G.t (k+1)) i) ∧
      slabPos (G.b k) (G.t (k+1)) i ≤ x then w k i else 0 := by
  by_cases hs : k < G.N
  · have ht' : G.t k ≤ G.t (k+1) :=
      ht (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) (by omega)
    have ht'' : G.t (k+1) ≤ G.t (k+1+1) :=
      ht (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) (by omega)
    have he (z) := (hr (k+1) hs _ ⟨le_rfl,ht''⟩ z).trans (hr k hk _ ⟨ht',le_rfl⟩ z).symm
    exact select_atoms he (fun y => k < G.N ∧ G.t (k+1) ≤ Γ y ∧ y ≤ x)
  · simp [carried,hs,show ¬ k+1 ≤ G.N from hs]

theorem contribution (Z : Stops G γ Γ) (w : ∀ k, Fin (G.b k).m → ℝ)
    (F : ℝ → ℝ → ℝ) (hr : Represents G w F) (ht : MonotoneOn G.t (Iic (G.N+1)))
    (hκ : 0 < κ) (h : Secants G Γ κ) {k : ℕ} (hk : k ≤ G.N) (x : ℝ) :
    (∑ i, if across G Γ k i ∧ Z.finish k i ≤ x then w k i else 0) =
      (F (min (G.t (k+1)) (Γ x)) x - carried G Γ w (k+1) x) -
      (F (min (G.t k) (Γ x)) x - carried G Γ w k x) := by
  let t := max (G.t k) (min (G.t (k+1)) (Γ x))
  have hrow : G.t k ≤ G.t (k+1) :=
    ht (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) (by omega)
  have hc : t ∈ Icc (G.t k) (G.t (k+1)) :=
    ⟨le_max_left _ _,max_le hrow (min_le_left _ _)⟩
  have he : F (min (G.t (k+1)) (Γ x)) x - F (min (G.t k) (Γ x)) x =
      F t x - F (G.t k) x := by
    rcases le_total (G.t k) (Γ x) with h'|h'
    · rw [show t = min (G.t (k+1)) (Γ x) from max_eq_right (le_min hrow h'),min_eq_left h']
    rw [min_eq_right h',min_eq_right (h'.trans hrow),
      show t = G.t k from max_eq_left ((min_le_right _ _).trans h'),sub_self,sub_self]
  rw [sub_sub_sub_comm,he,← hr k hk _ hc x,← hr k hk _ ⟨le_rfl,hrow⟩ x,hr.next ht hk x]
  unfold leftTailSum carried
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [show slabPos (G.b k) t i ≤ x ↔ Z.finish k i ≤ x from (Z.test hκ h hk i x).symm]
  simp only [across,hk,true_and]
  by_cases hend : k < G.N ∧ G.t (k+1) ≤ Γ (slabPos (G.b k) (G.t (k+1)) i)
  · obtain ⟨ha,hh⟩ := Z.late k hk i hend.2
    unfold alive at ha
    simp [ha,hend.1,hend.2,Stops.finish,hh]
  by_cases ha : G.t k ≤ Γ (slabPos (G.b k) (G.t k) i)
  · simp only [show (k < G.N ∧ G.t (k+1) ≤ Γ (slabPos (G.b k) (G.t (k+1)) i) ∧
        slabPos (G.b k) (G.t (k+1)) i ≤ x) ↔ False from
        iff_false_intro (fun hh => hend ⟨hh.1,hh.2.1⟩)]
    simp [ha,hend]
  · have he' := Z.early k hk i ha
    have hh : ¬ (k < G.N ∧ G.t (k+1) ≤ Γ (slabPos (G.b k) (G.t (k+1)) i) ∧
        slabPos (G.b k) (G.t (k+1)) i ≤ x) := fun hh => hend ⟨hh.1,hh.2.1⟩
    simp [ha,hh,Stops.finish,he']

theorem projection (Z : Stops G γ Γ) (w : ∀ k, Fin (G.b k).m → ℝ)
    (F : ℝ → ℝ → ℝ) (hr : Represents G w F) (ht : MonotoneOn G.t (Iic (G.N+1)))
    (h₀ : G.t 0 = 0) (h₁ : G.t (G.N+1) = 8)
    (hκ : 0 < κ) (h : Secants G Γ κ) (hΓ : ∀ x, Γ x ∈ Icc 0 8) (x : ℝ) :
    leftTailSum Z.place (fun j => if across G Γ j.1 j.2 then w j.1 j.2 else 0) x =
      F (Γ x) x := by
  have hrow : G.t 0 ≤ G.t (0+1) := ht (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) (by omega)
  have hstart : carried G Γ w 0 x = F (G.t 0) x := by
    rw [← hr 0 (Nat.zero_le _) _ ⟨le_rfl,hrow⟩ x]
    unfold carried leftTailSum
    exact Finset.sum_congr rfl fun i _ => by
      simp [show G.t 0 ≤ Γ (slabPos (G.b 0) (G.t 0) i) by rw [h₀]; exact (hΓ _).1]
  have hend : carried G Γ w (G.N+1) x = 0 := by simp [carried]
  let q := fun k => F (min (G.t k) (Γ x)) x - carried G Γ w k x
  have hsum : (∑ k : Fin (G.N+1), (q (k.val+1) - q k.val)) = q (G.N+1) - q 0 := by
    rw [Fin.sum_univ_eq_sum_range ( fun k => q (k+1)-q k), Finset.sum_range_sub]
  unfold leftTailSum
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ k : Fin (G.N+1), (q (k.val+1) - q k.val) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Eq.trans ?_ (contribution Z w F hr ht hκ h (Nat.le_of_lt_succ k.isLt) x)
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hx : across G Γ k i <;> simp [Stops.place,hx]
    _ = F (Γ x) x := by
      rw [hsum]
      unfold q
      rw [hend,hstart,h₀,h₁,min_eq_left (hΓ x).1,min_eq_right (hΓ x).2,sub_zero,sub_self,sub_zero]

end Glass.Evolution12.Run.Graph
