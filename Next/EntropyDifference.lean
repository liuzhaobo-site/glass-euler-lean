import Next.EntropyApprox

open MeasureTheory Filter
open scoped Topology
namespace Glass

/-- The two endpoint errors control the error in the total entropy
increment, with no separate integrability condition on the limit. -/
theorem entropy_difference {a b c : ℕ → ℝ → ℝ} {d : ℝ → ℝ}
    (ha : ∀ n, Integrable (a n) (dx 1)) (hb : ∀ n, Integrable (b n) (dx 1))
    (ht : Tendsto (fun n => ∫ x, |a n x| ∂dx 1) atTop (𝓝 0))
    (hs : Tendsto (fun n => ∫ x, |b n x| ∂dx 1) atTop (𝓝 0))
    (he : ∀ n, ∀ᵐ x ∂dx 1, c n x - d x = a n x - b n x) :
    (∀ n, Integrable (fun x => c n x - d x) (dx 1)) ∧
    Tendsto (fun n => ∫ x, |c n x - d x| ∂dx 1) atTop (𝓝 0) := by
  have hi (n) : Integrable (fun x => c n x - d x) (dx 1) :=
    ((ha n).sub (hb n)).congr ((he n).mono fun _ hx => hx.symm)
  have h := ht.add hs
  rw [zero_add] at h
  refine ⟨hi, squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _) ?_ h⟩
  intro n
  rw [← integral_add (ha n).abs (hb n).abs]
  refine integral_mono_ae (hi n).abs ((ha n).abs.add (hb n).abs) ?_
  filter_upwards [he n] with x hx
  change |c n x - d x| ≤ |a n x| + |b n x|
  rw [hx]
  exact abs_sub _ _

end Glass
