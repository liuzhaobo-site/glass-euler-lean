import Next.SlabRow
import Next.TailReconstruction
import Next.SlabLoss

open Set MeasureTheory
namespace Glass

structure SlabData where
  m : ℕ
  p : ℕ → ℝ × ℝ × ℝ
  f : Fin m → SliceFront
  s : Fin m → ℝ
  a : Fin m → ℝ

noncomputable def slabPos (b : SlabData) (t : ℝ) (i : Fin b.m) := b.a i + b.s i*t

noncomputable def slabState (γ : ℝ) (b : SlabData) (i : ℕ) : State := rowGas γ (b.p i)

noncomputable def slabProfile (γ : ℝ) (b : SlabData) (t : ℝ) : Profile :=
  fun x => slabState γ b (Finset.univ.filter fun i => slabPos b t i ≤ x).card

noncomputable def slabJump (γ : ℝ) (b : SlabData) (F : State → ℝ) (i : Fin b.m) :=
  F (slabState γ b i.val) - F (slabState γ b (i.val+1))

theorem slab_reconstruction (γ : ℝ) (b : SlabData) (F : State → ℝ)
    (t : ℝ) (ht : Monotone (slabPos b t)) (x : ℝ) :
    F (slabProfile γ b t x) =
      slabSum (F (slabState γ b b.m)) (slabJump γ b F) b.s b.a t x := by
  let u := fun i => F (slabState γ b i)
  have h := tail_reconstruction (slabPos b t) u ht x
  have h' := tail_total b.m u
  have hs : (∑ i, slabJump γ b F i * front (b.s i) (b.a i) t x) =
      leftTailSum (slabPos b t) (fun i => u (i.val+1) - u i.val) x -
        ∑ i : Fin b.m, (u (i.val+1) - u i.val) := by
    unfold leftTailSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hle : b.a i + b.s i*t ≤ x
    · simp [front, slabPos, hle, not_lt.mpr hle]
    · simp [front, slabPos, hle, lt_of_not_ge hle, slabJump, u]
  rw [slabSum, hs, h, h']
  unfold slabProfile
  dsimp only [u]
  ring

end Glass
