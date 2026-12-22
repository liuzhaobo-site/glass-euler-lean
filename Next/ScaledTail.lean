import Next.SlabSound
import Next.EntropyRows

namespace Glass

/-- A positive spatial rescaling preserves the inclusive cutoff at each
front, so the entropy tail agrees pointwise with the rescaled profile. -/
theorem scaled_tail {γ δ S t L : ℝ} {K : Set (ℝ × ℝ × ℝ)} {b : SlabData}
    (hg : 1 < γ) (hL : 0 < L) (hm : Monotone (slabPos b t))
    (hf : ∀ i : Fin b.m, (b.f i).OnRow γ δ S K (b.p i.val) (b.p (i.val+1)) (b.s i))
    (ht : b.p b.m = b.p 0) (z : ℝ) :
    entropyTail γ (fun i => slabPos b t i / L) b.f z =
      entropy γ (slabProfile γ b t (L*z)) - entropy γ (slabState γ b 0) := by
  rw [← ((slab_sound hg hm hf ht).2 (L*z)).2]
  unfold entropyTail leftTailSum
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [div_le_iff₀ hL, mul_comm z L]

end Glass
