import Next.MatchedGraph

open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Glass

/-- The graph matching concerns only the physical shocks. -/
theorem history_entropy {γ R : ℝ} (hg : 1 < γ) (hR : R ≤ 1/2)
    {ι κ : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
    [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)]
    (A : ∀ n, ShockGraph (ι n)) (D : ∀ n, ShockGraph (κ n))
    (ha : ∀ n i, 0 < (A n).l i → (A n).x ((A n).dst i) ≤ (A n).x i)
    (hd : ∀ n i, 0 < (D n).l i → (D n).x i ≤ (D n).x ((D n).dst i))
    (hb : ∀ n, (A n).births + (D n).births ≤ R)
    (P : ℕ → EntropyRows) {T V : ℝ} (hv : 0 ≤ V)
    {B : ℕ → ℝ} (hb' : ∀ n, 0 ≤ B n) (hB : Tendsto B atTop (𝓝 0))
    (hP : ∀ n, (P n).Valid γ T V (B n))
    (hm : ∀ n, (P n).Matched (A n) (D n))
    (u v : Profile) :
    let f := fun z => entropy γ (v z) - entropy γ (u z)
    (∀ n, Integrable (fun x => (P n).changeS x - f x) (dx 1)) →
    Tendsto (fun n => ∫ x, |(P n).changeS x - f x| ∂dx 1) atTop (𝓝 0) →
    ∃ g : ℝ → ℝ, f =ᵐ[dx 1] g ∧
      (⨆ x ∈ Ioo (0:ℝ) 1, ENNReal.ofReal |g x|) + eVariationOn g (Ioo 0 1) ≤
        ENNReal.ofReal (16*shockCoeff γ * R^3) := by
  intro f hi ht
  let E := fun n => (P n).changeS - (P n).deposited γ
  have he (n) := EntropyRows.residual (hP n) hv (hb' n)
  have hz (n : ℕ) (x : ℝ) :
      (A n).gain γ x + (D n).gain γ x + E n x = (P n).changeS x := by
    rw [← EntropyRows.graph_eq (hm n) γ x]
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

