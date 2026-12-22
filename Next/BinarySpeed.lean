import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith

open Finset
namespace Glass

variable {ι : Type*}

private def BinaryOn (x v : ι → ℝ) (S : Finset ι) : Prop :=
  (∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i = x j → v i ≠ v j) ∧
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → j ≠ k → i ≠ k → ∀ t : ℝ, 0 < t →
    x i + t*v i = x j + t*v j → x j + t*v j ≠ x k + t*v k

private theorem binary_fixed (x u : ι → ℝ) (K : Finset ι) (V : ℝ)
    (hx : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → x i = x j → u i ≠ u j)
    (hu : ∀ i ∈ K, u i = 0 ∨ u i = V) : BinaryOn x u K := by
  refine ⟨hx,?_⟩
  intro i hi j hj k hk hij hjk hik t _ h₁ h₂
  have h (a : ι) (ha : a ∈ K) (b : ι) (hb : b ∈ K) (hab : a ≠ b)
      (he : x a + t*u a = x b + t*u b) : u a ≠ u b := by
    intro h
    rw [h] at he
    exact hx a ha b hb hab (add_right_cancel he) h
  have hsame : u i = u j ∨ u j = u k ∨ u i = u k := by
    rcases hu i hi with h|h <;> rcases hu j hj with g|g <;> rcases hu k hk with f|f <;>
      simp [h,g,f]
  exact hsame.elim (h i hi j hj hij h₁) (fun e =>
    e.elim (h j hj k hk hjk h₂) (h i hi k hk hik (h₁.trans h₂)))

/-- Avoid all previously assigned speeds and the speeds aimed at the
intersections of previously assigned lines. Parallel lines do not meet. -/
private theorem binary_insert [DecidableEq ι] {x v : ι → ℝ} {S : Finset ι}
    (h : BinaryOn x v S) {d : ι} (hd : d ∉ S) {l r : ℝ} (hl : l < r) :
    ∃ v' : ι → ℝ, v' d ∈ Set.Ioo l r ∧ (∀ i ∈ S, v' i = v i) ∧
      BinaryOn x v' (insert d S) := by
  let time (j k : ι) := (x j - x k) / (v k - v j)
  let bad (p : ι × ι) := (x p.1 + time p.1 p.2 * v p.1 - x d) / time p.1 p.2
  obtain ⟨w,hw,hn⟩ := (Set.Ioo_infinite hl).exists_notMem_finset
    (S.image v ∪ (S ×ˢ S).image bad)
  let v' (i : ι) := if i = d then w else v i
  have hnew : v' d = w := ite_eq_left rfl
  have hold (i : ι) (hi : i ∈ S) : v' i = v i :=
    ite_eq_right (fun he : i = d => hd (he ▸ hi))
  have hdiff (i : ι) (hi : i ∈ S) : v' d ≠ v' i := by
    rw [hnew, hold i hi]
    exact fun he => hn (mem_union.mpr (Or.inl (mem_image.mpr ⟨i,hi,he.symm⟩)))
  have avoid (j : ι) (hj : j ∈ S) (k : ι) (hk : k ∈ S) (hjk : j ≠ k)
      (t : ℝ) (ht : 0 < t) (he : x d + t*v' d = x j + t*v' j)
      (hf : x j + t*v' j = x k + t*v' k) : False := by
    rw [hnew, hold j hj] at he
    rw [hold j hj, hold k hk] at hf
    have hne : v k ≠ v j := by
      intro hv
      rw [hv] at hf
      exact h.1 j hj k hk hjk (add_right_cancel hf) hv.symm
    have htt : time j k = t :=
      (div_eq_iff (sub_ne_zero.mpr hne)).mpr (by linarith only [hf])
    refine hn (mem_union.mpr (Or.inr (mem_image.mpr
      ⟨(j,k),mem_product.mpr ⟨hj,hk⟩,?_⟩)))
    change (x j + time j k * v j - x d) / time j k = w
    rw [htt,div_eq_iff ht.ne']
    linarith only [he]
  refine ⟨v',hnew.symm ▸ hw,hold,?_,?_⟩
  · intro i hi j hj hij he
    rcases mem_insert.mp hi with rfl|hi' <;> rcases mem_insert.mp hj with rfl|hj'
    · exact (hij rfl).elim
    · exact hdiff _ hj'
    · exact (hdiff _ hi').symm
    · rw [hold i hi', hold j hj']
      exact h.1 i hi' j hj' hij he
  intro i hi j hj k hk hij hjk hik t ht he hf
  by_cases hi' : i = d
  · subst i
    exact avoid j (mem_of_mem_insert_of_ne hj hij.symm) k
      (mem_of_mem_insert_of_ne hk hik.symm) hjk t ht he hf
  have hi₀ := mem_of_mem_insert_of_ne hi hi'
  by_cases hj' : j = d
  · subst j
    exact avoid i hi₀ k (mem_of_mem_insert_of_ne hk hjk.symm) hik t ht he.symm (he.trans hf)
  have hj₀ := mem_of_mem_insert_of_ne hj hj'
  rcases mem_insert.mp hk with rfl|hk
  · exact avoid i hi₀ j hj₀ hij t ht (he.trans hf).symm he
  rw [hold i hi₀,hold j hj₀] at he
  rw [hold j hj₀,hold k hk] at hf
  exact h.2 i hi₀ j hj₀ k hk hij hjk hik t ht he hf

/-- Distinct fronts may start at the same point. Fixed fronts starting
together must already have distinct speeds. All triple meetings at
strictly positive times are excluded for this assignment of straight lines. -/
theorem binary_speed_shared [Fintype ι] (x u l r : ι → ℝ) (K : Finset ι) (V : ℝ)
    (hx : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → x i = x j → u i ≠ u j)
    (hu : ∀ i ∈ K, u i = 0 ∨ u i = V) (hl : ∀ i ∉ K, l i < r i) :
    ∃ v : ι → ℝ, (∀ i ∈ K, v i = u i) ∧ (∀ i ∉ K, v i ∈ Set.Ioo (l i) (r i)) ∧
      (∀ i j, i ≠ j → x i = x j → v i ≠ v j) ∧
      ∀ i j k : ι, i ≠ j → j ≠ k → i ≠ k → ∀ t : ℝ, 0 < t →
        x i + t*v i = x j + t*v j → x j + t*v j ≠ x k + t*v k := by
  classical
  have ext (T : Finset ι) (ht : ∀ i ∈ T, i ∉ K) :
      ∃ v : ι → ℝ, (∀ i ∈ K, v i = u i) ∧ (∀ i ∈ T, v i ∈ Set.Ioo (l i) (r i)) ∧
        BinaryOn x v (K ∪ T) := by
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨u,fun _ _ => rfl,by simp,by simpa using binary_fixed x u K V hx hu⟩
    | @insert d T hd ih =>
      have hdk := ht d (mem_insert_self _ _)
      obtain ⟨v,hv,hw,h⟩ := ih (fun i hi => ht i (mem_insert_of_mem hi))
      have hd' : d ∉ K ∪ T := by simp [hdk,hd]
      obtain ⟨v',hw',he,h'⟩ := binary_insert h hd' (hl d hdk)
      refine ⟨v',fun i hi => (he i (mem_union_left _ hi)).trans (hv i hi),?_,?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · exact hw'
        rw [he i (mem_union_right _ hi)]
        exact hw i hi
      · rw [union_insert]
        exact h'
  obtain ⟨v,hv,hw,h⟩ := ext (univ \ K) (fun _ hi => (mem_sdiff.mp hi).2)
  have hall (i : ι) : i ∈ K ∪ (univ \ K) := by by_cases h : i ∈ K <;> simp [h]
  exact ⟨v,hv,fun i hi => hw i (mem_sdiff.mpr ⟨mem_univ _,hi⟩),
    fun i j => h.1 i (hall i) j (hall j),
    fun i j k => h.2 i (hall i) j (hall j) k (hall k)⟩

theorem binary_speed [Fintype ι] (x u l r : ι → ℝ) (K : Finset ι) (V : ℝ)
    (hx : Function.Injective x) (hu : ∀ i ∈ K, u i = 0 ∨ u i = V)
    (hl : ∀ i ∉ K, l i < r i) :
    ∃ v : ι → ℝ, (∀ i ∈ K, v i = u i) ∧ (∀ i ∉ K, v i ∈ Set.Ioo (l i) (r i)) ∧
      ∀ i j k : ι, i ≠ j → j ≠ k → i ≠ k → ∀ t : ℝ, 0 < t →
        x i + t*v i = x j + t*v j → x j + t*v j ≠ x k + t*v k := by
  obtain ⟨v,hv,hw,_,h⟩ := binary_speed_shared x u l r K V
    (fun _ _ _ _ h he => (h (hx he)).elim) hu hl
  exact ⟨v,hv,hw,h⟩

end Glass
