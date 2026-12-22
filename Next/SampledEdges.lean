import Next.FiniteRiemann
import Next.SampleStep

open Set
namespace Glass

/-- Cell values at indices 1 through n+1, with constant tails. -/
noncomputable def sampleRow (f : ℝ → ℝ) (p : ℝ) (n i : ℕ) : ℝ :=
  if i = 0 ∨ n+1 < i then p else f (((i:ℝ)-1/2)/((n:ℝ)+1))

private theorem sampleRow_inside (f : ℝ → ℝ) (p : ℝ) (n : ℕ) {i : ℕ} (hi : i ≤ n) :
    sampleRow f p n (i+1) = f (((i:ℝ)+1/2)/((n:ℝ)+1)) := by
  rw [sampleRow,ite_eq_right (by omega),Nat.cast_add,Nat.cast_one]
  congr 1
  ring

theorem sampleRow_at (f : ℝ → ℝ) (p : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    sampleRow f p n (⌊x*((n:ℝ)+1)⌋₊+1) = f (sampleAt n x) := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hpos := mul_nonneg hx.1.le hn.le
  have hi : ⌊x*((n:ℝ)+1)⌋₊ < n+1 := by
    rw [Nat.floor_lt hpos,Nat.cast_add,Nat.cast_one]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hx.2 hn
  rw [sampleRow_inside f p n (Nat.le_of_lt_succ hi),natCast_floor_eq_intCast_floor hpos]
  rfl

theorem sampleRow_edges {f : ℝ → ℝ} {p B V : ℝ} (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hb : ∀ x ∈ Ioo 0 1, |f x-p| ≤ B)
    (hv : eVariationOn f (Ioo 0 1) ≤ ENNReal.ofReal V) (n : ℕ) :
    edgeSum (n+2) (sampleRow f p n) ≤ 2*B+V ∧ ∀ i : ℕ, |sampleRow f p n i-p| ≤ B := by
  let u := fun j : ℕ => ((j:ℝ)+1/2)/((n:ℝ)+1)
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hu : Monotone u := fun _ _ h => div_le_div_of_nonneg_right
    (add_le_add_left (Nat.cast_le.mpr h) _) hn.le
  have hm (i : ℕ) (hi : i ≤ n) : u i ∈ Ioo 0 1 := by
    have h : (i:ℝ) ≤ n := by exact_mod_cast hi
    exact ⟨div_pos (by positivity) hn,(div_lt_iff₀ hn).mpr (by linarith only [h])⟩
  let g := sampleRow f p n
  have hg (i : ℕ) : |g i-p| ≤ B := by
    cases i with
    | zero => simpa [g,sampleRow] using hB
    | succ i =>
      by_cases hi : i ≤ n
      · rw [show g (i+1) = f (u i) from sampleRow_inside f p n hi]
        exact hb _ (hm i hi)
      · have ht : n+1 < i+1 := by omega
        simpa [g,sampleRow,ht] using hB
  have hv' := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((eVariationOn.sum_le_of_monotoneOn_Iic (f := f) (hu.monotoneOn _) hm).trans hv)
  rw [ENNReal.toReal_sum (fun _ _ => edist_ne_top _ _),ENNReal.toReal_ofReal hV] at hv'
  have hmid : (∑ i ∈ Finset.range n, |g (i+1)-g (i+1+1)|) ≤ V := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hv'
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [← dist_edist,Real.dist_eq,abs_sub_comm (f _)]
    unfold g
    rw [sampleRow_inside f p n h.le,sampleRow_inside f p n h]
  refine ⟨?_,hg⟩
  change edgeSum (n+2) g ≤ _
  have h₀ : g 0 = p := by simp [g,sampleRow]
  have h₁ : g (n+1+1) = p := by simp [g,sampleRow]
  rw [edgeSum,Finset.sum_range_succ _ (n+1),Finset.sum_range_succ' _ n,
    h₀,h₁,abs_sub_comm p]
  linarith only [hmid,hg 1,hg (n+1)]

end Glass
