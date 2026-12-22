import Next.CubicLimit
import Next.AuxiliaryProjection

open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Glass

/-- The cubic estimate for an actual entropy change given a convergent
finite projection expansion and vanishing instantaneous auxiliary mass. -/
theorem projected_entropy {γ R : ℝ} (hg : 1 < γ) (hR : R ≤ 1/2)
    {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
    [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)]
    (A : ∀ n, ShockGraph (ι n)) (D : ∀ n, ShockGraph (κ n))
    (ha : ∀ n i, 0 < (A n).l i → (A n).x ((A n).dst i) ≤ (A n).x i)
    (hd : ∀ n i, 0 < (D n).l i → (D n).x i ≤ (D n).x ((D n).dst i))
    (hb : ∀ n, (A n).births + (D n).births ≤ R)
    {α : ℕ → Type*} [∀ n, Fintype (α n)]
    (e x y t₀ t₁ : ∀ n, α n → ℝ)
    {T S : ℝ} (hT : 0 ≤ T) (hS : 0 ≤ S)
    (hxy : ∀ n i, x n i ≤ y n i)
    (hspan : ∀ n i, y n i - x n i ≤ S * (t₁ n i - t₀ n i))
    (ht : ∀ n i, 0 ≤ t₀ n i ∧ t₀ n i ≤ t₁ n i ∧ t₁ n i ≤ T)
    {B : ℕ → ℝ} (hB : Tendsto B atTop (𝓝 0))
    (he : ∀ n, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      auxiliaryGain (fun i => |e n i|) (t₀ n) (t₁ n) t ≤ B n)
    (u v : Profile) :
    let f := fun z => entropy γ (v z) - entropy γ (u z)
    let E := fun n => auxiliaryGain (e n) (x n) (y n)
    let G := fun n y => (A n).gain γ y + (D n).gain γ y
    (∀ n, Integrable (fun x => G n x + E n x - f x) (dx 1)) →
    Tendsto (fun n => ∫ x, |G n x + E n x - f x| ∂dx 1) atTop (𝓝 0) →
    ∃ g : ℝ → ℝ, f =ᵐ[dx 1] g ∧
      (⨆ x ∈ Ioo (0:ℝ) 1, ENNReal.ofReal |g x|) + eVariationOn g (Ioo 0 1) ≤
        ENNReal.ofReal (16*shockCoeff γ * R^3) := by
  intro f E G hj hj'
  have h (n : ℕ) : Integrable (E n) (dx 1) ∧
      (∫ z, |E n z| ∂dx 1) ≤ S * (T * B n) :=
    auxiliary_projection (e n) (x n) (y n) (t₀ n) (t₁ n) hS (hxy n) (hspan n)
      (auxiliary_duration (e n) (t₀ n) (t₁ n) hT (ht n) (he n))
  refine retained_limit hg hR A D ha hd hb (E := E) (f := f) (fun n => (h n).1) hj ?_ hj'
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => (h n).2) ?_
  simpa only [mul_zero] using (hB.const_mul T).const_mul S

end Glass

