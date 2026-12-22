import Next.TailReconstruction
import Next.PassiveSlice

namespace Glass

/-- Recover the acoustic variables and the entropy on a sorted slice,
including all fronts at the evaluation point. Equal far-field states
cancel the total jump of the left-going combination. -/
theorem slice_states {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) (f : Fin n → SliceFront)
    (u : ℕ → ℝ × ℝ × ℝ) (hx : Monotone x)
    (h : ∀ i, (f i).deltaState γ = u (i.val+1) - u i.val) (ht : u n = u 0) :
    (∑ i, (((f i).deltaState γ).2.1 - ((f i).deltaState γ).1)) = 0 ∧
    ∀ y, let j := (Finset.univ.filter fun i => x i ≤ y).card
         acousticSlice γ x f y = acousticPair ((u j).1-(u 0).1,(u j).2.1-(u 0).2.1) ∧
         leftTailSum x (fun i => ((f i).deltaState γ).2.2) y = (u j).2.2 - (u 0).2.2 := by
  constructor
  · rw [Finset.sum_sub_distrib]
    simp only [h,Prod.fst_sub,Prod.snd_sub,tail_total n (fun k => (u k).2.1),
      tail_total n (fun k => (u k).1),ht,sub_self]
  intro y
  simp only [acousticSlice,h,Prod.fst_sub,Prod.snd_sub,
    tail_reconstruction x (fun k => (u k).1) hx y,
    tail_reconstruction x (fun k => (u k).2.1) hx y,
    tail_reconstruction x (fun k => (u k).2.2) hx y,and_self]

end Glass
