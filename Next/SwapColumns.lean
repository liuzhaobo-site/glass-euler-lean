import Next.SlicePairs

/-! §§7.2, 8.4. Reindex the full mass variation before taking its
derivative, including the variation at zero mass. -/
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem principalColumn_perm {ι : Type} [Fintype ι] [DecidableEq ι]
    (γ ε : ℝ) (A : ℝ → GasMatrix) (p q : ι → ι → ℝ) (m : ι → ℝ)
    (f : ι → ℝ → ℝ) (π : Equiv.Perm ι) (hp : ∀ i j, q i j = p (π i) (π j))
    (l : ι) :
    principalColumn γ ε A q (m ∘ π) (f ∘ π) l = principalColumn γ ε A p m f (π l) := by
  have hb (u : ι → ℝ) (i : ι) : blendMass q (u ∘ π) i = blendMass p u (π i) := by
    simp only [blendMass,hp,Function.comp_apply]
    exact Equiv.sum_comp π (fun j => p (π i) j * u j)
  have hf (u : ι → ℝ) (x : ℝ) :
      blendField γ ε q (f ∘ π) (u ∘ π) x = blendField γ ε p f u x := by
    simp only [blendField,hb,Function.comp_apply]
    exact Equiv.sum_comp π (fun i => (u i * f i x) • shockField γ ε (blendMass p u i))
  apply congrArg (fun g : ℝ → ℝ → GasMatrix =>
    ∫ x, A x * deriv (g x) (m (π l)) * (A x)⁻¹)
    (a₁ := fun x t => blendField γ ε q (f ∘ π) (Function.update (m ∘ π) l t) x)
    (a₂ := fun x t => blendField γ ε p f (Function.update m (π l) t) x)
  funext x t
  rw [← Function.update_comp_eq_of_injective m π.injective l t,hf]

private theorem sum_swap {ι κ ν : Type} {a a' : ι → GasMatrix}
    {d : κ → GasMatrix} {k : ν → GasMatrix} {π : Equiv.Perm ι}
    {i : Labels ι κ ν} (ha : ∀ l, a' l = a (π l)) :
    Sum.elim (Sum.elim a' d) k i = Sum.elim (Sum.elim a d) k (swapLabel κ ν π i) := by
  rcases i with (l|i)|r
  · exact ha l
  · rfl
  · rfl

theorem swap_columns {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ) (Z : Fin L → ℝ) (Y : ν → ℝ)
    (S : Finset κ) (t : ℝ) (v : SliceState L κ ν) (A : ℝ → GasMatrix)
    (π : Equiv.Perm (Fin L))
    (hg : ∀ i j, groupWeight H₀ w (Z ∘ π) t i j = groupWeight H₀ w Z t (π i) (π j))
    (i : Labels (Fin L) κ ν) :
    sliceColumns γ H₀ φ w (Z ∘ π) Y S t (swapState π v) A i =
      sliceColumns γ H₀ φ w Z Y S t v A (swapLabel κ ν π i) := by
  have hh := principalColumn_perm γ (-1) A (groupWeight H₀ w Z t)
    (groupWeight H₀ w (Z ∘ π) t) (fun j => max (v.2.1 (la j)) 0)
    (fun j x => leafShape φ (w^5) (x-v.1.1 j)) π hg
  simp only [Function.comp_def] at hh
  simp only [sliceColumns,swapState_a,swapState_d,swapState_la,swapState_ld,Function.comp_def]
  exact sum_swap hh

end Glass.LeafTable
