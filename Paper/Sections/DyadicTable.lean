import Paper.Sections.MeshSchedule
import Paper.Sections.DyadicCount

/-! §9, (9.1). A principal d label is an occupied dyadic interval of a
specific generation. Different mesh cells may therefore use the same label.
There are n+1 generations in this indexing. -/
noncomputable section
open Set Finset
namespace Glass

def dyadicPairs (N n : ℕ) : Finset (Fin (n+1) × ℤ) :=
  univ.image (fun p : Fin (n+1) × Fin (10*N) =>
    (p.1,⌊(2:ℝ)^p.1.val * meshCenter N p.2⌋))

abbrev DyadicLabel (N n : ℕ) := ↥(dyadicPairs N n)

namespace DyadicLabel
variable {N n : ℕ}

def ofCell (j : Fin (n+1)) (u : Fin (10*N)) : DyadicLabel N n :=
  ⟨(j,⌊(2:ℝ)^j.val * meshCenter N u⌋),
    mem_image.mpr ⟨(j,u),mem_univ _,rfl⟩⟩

def level (a : DyadicLabel N n) : Fin (n+1) := a.val.1

def start (H : ℝ) (a : DyadicLabel N n) := startD H (level a).val a.val.2

def mass (b : ℝ) (a : DyadicLabel N n) := b / 4^(level a).val

theorem cover (a : DyadicLabel N n) : ∃ j u, ofCell j u = a := by
  obtain ⟨⟨j,u⟩,_,he⟩ := mem_image.mp a.property
  exact ⟨j,u,Subtype.ext he⟩

theorem ofCell_iff (j k : Fin (n+1)) (u v : Fin (10*N)) :
    ofCell j u = ofCell k v ↔ j = k ∧
      ⌊(2:ℝ)^j.val * meshCenter N u⌋ = ⌊(2:ℝ)^k.val * meshCenter N v⌋ := by
  rw [Subtype.ext_iff]
  simp only [ofCell,Prod.mk.injEq]

theorem start_ofCell (H : ℝ) (j : Fin (n+1)) (u : Fin (10*N)) :
    start H (ofCell j u) = dyadic H j.val (meshCenter N u) := rfl

theorem mass_ofCell (b : ℝ) (j : Fin (n+1)) (u : Fin (10*N)) :
    mass b (ofCell j u) = b / 4^j.val := rfl

theorem distinct {a d : DyadicLabel N n} (had : a ≠ d) :
    (level a).val ≠ (level d).val ∨ a.val.2 ≠ d.val.2 := by
  by_contra! h
  exact had (Subtype.ext (Prod.ext (Fin.ext h.1) h.2))

theorem separation (H : ℝ) {a d : DyadicLabel N n} (had : a ≠ d) :
    32/(2:ℝ)^(n+1) ≤ |start H a - start H d| :=
  startD_separation (level a).isLt (level d).isLt (distinct had)

theorem start_injective (H : ℝ) : Function.Injective (start (N := N) (n := n) H) :=
  fun a d h => Classical.byContradiction fun hn => startD_ne H (distinct (a := a) (d := d) hn) h

theorem start_site (H : ℝ) (a : DyadicLabel N n) :
    ∃ y ∈ Icc (-1:ℝ) 2, start H a = dyadic H (level a).val y := by
  obtain ⟨j,u,rfl⟩ := cover a
  have hN : 0 < N := by have := u.isLt; omega
  exact ⟨meshCenter N u,Icc_subset_Icc (by norm_num) (by norm_num) (meshCenter_mem hN u),rfl⟩

theorem count (N : ℕ) (j : Fin (n+1)) :
    (univ.filter fun a : DyadicLabel N n => level a = j).card ≤ 4*2^j.val := by
  refine dyadic_count _ (Y := start 0) 0 j.val ?_ (start_injective 0).injOn
  intro i hi
  have he : level i = j := (mem_filter.mp hi).2
  rw [← he]
  exact start_site 0 i

theorem fine (h : 2^n ≤ N) (j : Fin (n+1)) :
    meshWidth 0 N ≤ (1/(2:ℝ)^j.val)/8 := by
  have hj : 2^j.val ≤ N := (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
    (Nat.le_of_lt_succ j.isLt)).trans h
  have hn : 0 < N := lt_of_lt_of_le (by positivity) h
  rw [meshWidth,← div_mul_eq_div_div]
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  nlinarith only [show (2:ℝ)^j.val ≤ N by exact_mod_cast hj]

end DyadicLabel
end Glass
