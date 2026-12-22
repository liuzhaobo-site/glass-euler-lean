import Paper.Sections.PrimitiveRules

/-! §9.3. Add primitive estimates over finite label sets. -/
open Set MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass.PrimitiveBound
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} {f : ι → ℝ → GasMatrix} {D : ι → ℝ}

theorem mono {g : ℝ → GasMatrix} {B C : ℝ} (h : PrimitiveBound g B) (hb : B ≤ C) :
    PrimitiveBound g C := by
  obtain ⟨P,hi,hp,he⟩ := h
  exact ⟨P,hi,hp.trans hb,he⟩

theorem finsetSum (I : Finset ι)
    (h : ∀ i ∈ I, PrimitiveBound (f i) (D i))
    (hf : ∀ i ∈ I, IntegrableOn (f i) (Ioo 0 1)) :
    PrimitiveBound (fun x => ∑ i ∈ I, f i x) (∑ i ∈ I, D i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa using of_integrable (f := fun _ => 0) (integrable_zero _ _ _)
  | @insert i I hi ih =>
    have hsub := Finset.subset_insert i I
    have hint (j) (hj : j ∈ I) := hf j (hsub hj)
    have hp := ih (fun j hj => h j (hsub hj)) hint
    have hm := Finset.mem_insert_self i I
    simp only [Finset.sum_insert hi]
    exact (h i hm).add hp (hf i hm) (integrable_finsetSum I hint)

theorem sum [Fintype ι] (h : ∀ i, PrimitiveBound (f i) (D i))
    (hf : ∀ i, IntegrableOn (f i) (Ioo 0 1)) :
    PrimitiveBound (fun x => ∑ i, f i x) (∑ i, D i) :=
  finsetSum Finset.univ (fun i _ => h i) (fun i _ => hf i)

end Glass.PrimitiveBound
