import Next.MovingGraph

open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Glass

/-- Finite-row hypotheses. The only limit required here is L¹ convergence
of the computed entropy increments. No variation bound is an input. -/
def EntropyApprox (γ R T V : ℝ) (u v : Profile) : Prop :=
  ∃ (ι κ : ℕ → Type) (_ : ∀ n, Fintype (ι n)) (_ : ∀ n, Fintype (κ n))
    (_ : ∀ n, DecidableEq (ι n)) (_ : ∀ n, DecidableEq (κ n))
    (A : ∀ n, ShockGraph (ι n)) (D : ∀ n, ShockGraph (κ n))
    (P : ℕ → EntropyRows) (B : ℕ → ℝ),
    (∀ n i, 0 < (A n).l i → (A n).x ((A n).dst i) ≤ (A n).x i) ∧
    (∀ n i, 0 < (D n).l i → (D n).x i ≤ (D n).x ((D n).dst i)) ∧
    (∀ n, (A n).births + (D n).births ≤ R) ∧
    (∀ n, 0 ≤ B n) ∧ Tendsto B atTop (𝓝 0) ∧
    (∀ n, (P n).Valid γ T V (B n)) ∧
    (∀ n, (P n).MovingMatch (A n) (D n)) ∧
    let f := fun z => entropy γ (v z) - entropy γ (u z)
    (∀ n, Integrable (fun x => (P n).changeS x - f x) (dx 1)) ∧
    Tendsto (fun n => ∫ x, |(P n).changeS x - f x| ∂dx 1) atTop (𝓝 0)

theorem entropy_of_rows {γ R T V : ℝ} (hg : 1 < γ) (hR : R ≤ 1/2)
    (hv : 0 ≤ V) {u v : Profile} (h : EntropyApprox γ R T V u v) :
    let f := fun z => entropy γ (v z) - entropy γ (u z)
    ∃ g : ℝ → ℝ, f =ᵐ[dx 1] g ∧
      (⨆ x ∈ Ioo (0:ℝ) 1, ENNReal.ofReal |g x|) + eVariationOn g (Ioo 0 1) ≤
        ENNReal.ofReal (16*shockCoeff γ * R^3) := by
  obtain ⟨ι,κ,fi,fk,di,dk,A,D,P,B,ha,hd,hb,hb',hB,hP,hm,hi,ht⟩ := h
  intro f
  let E := fun n => (P n).changeS - (P n).deposited γ
  have he (n) := EntropyRows.residual (hP n) hv (hb' n)
  have hz (n : ℕ) (x : ℝ) :
      (A n).gain γ x + (D n).gain γ x + E n x = (P n).changeS x := by
    rw [← EntropyRows.moving_graph_eq (hm n) γ x]
    change _ + ((P n).changeS x - (P n).deposited γ x) = _
    abel
  refine retained_limit hg hR A D ha hd hb (E := E) (f := f) (fun n => (he n).1) ?_ ?_ ?_
  · simp only [hz]
    exact hi
  · refine squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _)
      (fun n => (he n).2) ?_
    simpa only [mul_zero,zero_mul] using (hB.const_mul V).mul_const T
  · simp only [hz]
    exact ht

end Glass

