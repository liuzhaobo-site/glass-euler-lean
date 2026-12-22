import Next.SlabProfile
import Next.SliceStates
import Next.PairNorm

namespace Glass

theorem SliceFront.OnRow.deltaState_eq {γ δ S s : ℝ} {K : Set (ℝ × ℝ × ℝ)}
    {p q : ℝ × ℝ × ℝ} {f : SliceFront} (h : f.OnRow γ δ S K p q s) :
    f.deltaState γ = q - p := by
  cases f with
  | wave a i σ =>
    obtain ⟨rfl,rfl,_⟩ := h
    rfl
  | auxiliary e => exact h.2.2.1.symm

/-- On an ordered slab the cumulative acoustic and entropy jumps are
exactly the differences from the left tail, including at coincident fronts. -/
theorem slab_sound {γ δ S t : ℝ} {K : Set (ℝ × ℝ × ℝ)} {b : SlabData}
    (hg : 1 < γ) (hm : Monotone (slabPos b t))
    (hf : ∀ i : Fin b.m, (b.f i).OnRow γ δ S K (b.p i.val) (b.p (i.val+1)) (b.s i))
    (ht : b.p b.m = b.p 0) :
    (∑ i, (((b.f i).deltaState γ).2.1 - ((b.f i).deltaState γ).1)) = 0 ∧
    ∀ y, acousticSlice γ (slabPos b t) b.f y =
        p2 γ (slabProfile γ b t y) - p2 γ (slabState γ b 0) ∧
      leftTailSum (slabPos b t) (fun i => ((b.f i).deltaState γ).2.2) y =
        entropy γ (slabProfile γ b t y) - entropy γ (slabState γ b 0) := by
  obtain ⟨hz,h⟩ := slice_states γ (slabPos b t) b.f b.p hm
    (fun i => (hf i).deltaState_eq) ht
  have hp (k : ℕ) : p2 γ (slabState γ b k) = acousticPair ((b.p k).1,(b.p k).2.1) := by
    rw [p2,slabState,rowGas,gasState_pressure hg,Real.log_exp]
    rfl
  refine ⟨hz,fun y => ⟨?_,?_⟩⟩
  · rw [slabProfile,hp,hp,← map_sub]
    exact (h y).1
  · simp only [slabProfile,slabState,rowGas,gasState_entropy hg]
    exact (h y).2

end Glass
