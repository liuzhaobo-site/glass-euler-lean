import Next.SlicePairs

/-! §§7.3, 8.4. The per-unit cut correction respects a relabelling of
the left family. The masses and profile are frozen during differentiation. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

private theorem cutAverage_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    {m : ι → ℝ} {n : κ → ℝ} {q : ι → ℝ → ℝ} {p : κ → ℝ → ℝ}
    (A : ℝ → GasMatrix) {T : ι → GasMatrix} {U : κ → GasMatrix}
    (hm : ∀ i, m i = n (e i)) (hq : ∀ i, q i = p (e i)) (ht : ∀ i, T i = U (e i)) :
    cutAverage m q A T = cutAverage n p A U := by
  unfold cutAverage
  rw [Fintype.sum_equiv e m n hm]
  apply congrArg (fun B : GasMatrix => (∑ i, n i)⁻¹ • B)
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [hq i,ht i]

theorem swap_payment {L N : ℕ} {κ : Type} [Fintype κ]
    (γ : ℝ) (H₀ φ : ℝ → ℝ) (Z : Fin L → ℝ) (t : ℝ)
    (v : SliceState L κ (Fin (10*N))) (A : ℝ → GasMatrix) (x : ℝ)
    (π : Equiv.Perm (Fin L))
    (hg : ∀ s i j, groupWeight H₀ (meshWidth 0 N) (Z ∘ π) s i j =
      groupWeight H₀ (meshWidth 0 N) Z s (π i) (π j))
    (l : Fin L) (r : Fin (10*N)) :
    slicePayment γ H₀ φ (Z ∘ π) (pattern H₀ (meshWidth 0 N) (Z ∘ π) t) t
        (swapState π v) A x l r =
      slicePayment γ H₀ φ Z (pattern H₀ (meshWidth 0 N) Z t) t v A x (π l) r := by
  let w := meshWidth 0 N
  let e : {i // pattern H₀ w (Z ∘ π) t l i} ≃ {i // pattern H₀ w Z t (π l) i} :=
    Equiv.subtypeEquiv π fun i => by simp only [pattern,w,hg]
  have hcut : sliceCut γ H₀ φ w (Z ∘ π) (meshCenter N) (pattern H₀ w (Z ∘ π) t) t
      (swapState π v) A l =
      sliceCut γ H₀ φ w Z (meshCenter N) (pattern H₀ w Z t) t v A (π l) := by
    unfold sliceCut
    refine cutAverage_reindex e A (fun _ => rfl) (fun _ => rfl) ?_
    intro i
    apply congrArg (fun f : ℝ → GasMatrix => deriv f t)
    funext s
    apply congrArg (shockField γ (-1))
    simp only [blendMass,w,hg,swapState_la]
    exact Equiv.sum_comp π (fun j => groupWeight H₀ (meshWidth 0 N) Z s (π i.val) j *
      max (v.2.1 (la j)) 0)
  unfold slicePayment
  dsimp only
  rw [hcut]
  rfl

end Glass.LeafTable
