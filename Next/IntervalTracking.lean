import Next.NormalizedPassive
import Next.WindowNorm
import Next.WindowPosition

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Glass

/-- Physical positions and flights are tested on [0,L]. The profiles
and entropy projections in the convergence assumptions use z=x/L. -/
def IntervalTracking (γ L A V : ℝ) (U : Path) (p : State) : Prop :=
  ∃ (W : ℝ) (m : ℝ → ℕ → ℕ) (x : ∀ t n, Fin (m t n) → ℝ)
      (f : ∀ t n, Fin (m t n) → SliceFront) (fresh : ∀ n, Fin (m 4 n) → ℝ),
    let u := fun t y => p2 γ (windowPath L U t y) - p2 γ p
    (∀ t ∈ Icc (0:ℝ) 8, ∀ n,
      (∀ i, (f t n i).Small γ V) ∧
      (∑ i, (((f t n i).deltaState γ).2.1 - ((f t n i).deltaState γ).1)) = 0 ∧
      (∑ i, (|(f t n i).left|+|(f t n i).right|)) ≤ A ∧
      (∑ i, (f t n i).extra) ≤ A*V) ∧
    (∀ n, (∀ i, 0 ≤ fresh n i) ∧ (∑ i, fresh n i) ≤ A*V ∧
      (∀ i, fresh n i < |(f 4 n i).left| → DirectFlight 0 L (x 4 n i) false) ∧
      (∀ i, fresh n i < |(f 4 n i).right| → DirectFlight 0 L (x 4 n i) true)) ∧
    (∀ t ∈ Icc (0:ℝ) 8, Integrable (u t) (dx 1) ∧
      Tendsto (fun n => ∫ y, ‖acousticSlice γ (x t n) (f t n) (L*y) - u t y‖ ∂dx 1)
        atTop (𝓝 0)) ∧
    0 ≤ W ∧ (∀ t ∈ Icc (0:ℝ) 8, EntropyApprox γ A 8 W (windowPath L U 0) (windowPath L U t))

theorem IntervalTracking.compress {γ L A V : ℝ} {U : Path} {p : State}
    (h : IntervalTracking γ L A V U p) (hL : 0 < L) (hl : L ≤ 2) :
    PassiveTracking γ A V (windowPath L U) p := by
  obtain ⟨W,m,x,f,fresh,hs,hf,ht,hw,hE⟩ := h
  let X := fun t n (i : Fin (m t n)) => windowPosition L (x t n i)
  refine ⟨W,m,X,f,fresh,hs,?_,?_,hw,hE⟩
  · intro n
    obtain ⟨hn,hb,h₁,h₂⟩ := hf n
    exact ⟨hn,hb,fun i hi => window_flight hL hl (h₁ i hi),
      fun i hi => window_flight hL hl (h₂ i hi)⟩
  · intro t ht'
    refine ⟨(ht t ht').1,(ht t ht').2.congr' (Eventually.of_forall fun n => ?_)⟩
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ y ∂dx 1, y ∈ Ioo (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioo]
      with y hy
    have he : acousticSlice γ (X t n) (f t n) y =
        acousticSlice γ (x t n) (f t n) (L*y) := by
      simp only [acousticSlice,leftTailSum,X,windowPosition_le hL _ hy.1.le]
    simp only [he]

end Glass

