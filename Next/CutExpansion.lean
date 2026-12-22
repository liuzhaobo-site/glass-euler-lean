import Next.GroupDerivative
import Next.PaymentRatio

/-! §7.3. The cut contribution per unit mass before the payment in (7.6).
No division by a positive group mass is needed, even for an empty group. -/

open MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem cutAverage_expand {ι : Type} [Fintype ι] (g : ι → ℝ) (p : ι → ℝ → ℝ)
    (A : ℝ → GasMatrix) (D : ι → GasMatrix) (r : ι → ι → ℝ) :
    cutAverage g (fun i x => g i * p i x) A (fun i => (∑ k, r i k * g k) • D i) =
      ∑ i, ∑ k, (massRatio g i k * r i k) • ordinaryColumn A (p i) (D i) := by
  have h (i : ι) (c x : ℝ) :
      (g i * p i x) • (A x * (c • D i) * (A x)⁻¹) =
        (g i * c) • (A x * (p i x • D i) * (A x)⁻¹) := by
    simp only [mul_smul_comm,smul_mul_assoc,smul_smul]
    rw [mul_right_comm]
  simp only [cutAverage,h,integral_smul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum,Finset.sum_smul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [smul_smul,massRatio,div_eq_mul_inv,ordinaryColumn]
  congr 1
  ring

variable {L : ℕ} {κ ν : Type} {γ : ℝ} {H₀ : ℝ → ℝ}

theorem sliceCut_expand (hg : 1 < γ) (hc : IsCutProfile H₀) (Z : Fin L → ℝ)
    (w t : ℝ) (v : SliceState L κ ν) (Y : ν → ℝ) (φ : ℝ → ℝ)
    (A : ℝ → GasMatrix) (P : CutPattern L) (l : Fin L)
    (hz : ∀ i, P l i → ∀ k, ¬ P l k → groupDerivative H₀ w Z t i k = 0) :
    let m := fun i => max (v.2.1 (la i)) 0
    let g := fun i : {i // P l i} => m i.val
    sliceCut γ H₀ φ w Z Y P t v A l =
      ∑ i : {i // P l i}, ∑ k : {k // P l k},
        (massRatio g i k * groupDerivative H₀ w Z t i.val k.val) •
          ordinaryColumn A (fun x => leafShape φ (w^5) (x-v.1.1 i.val))
            (deriv (shockField γ (-1)) (blendMass (groupWeight H₀ w Z t) m i.val)) := by
  intro m g
  let r := fun i k : {i // P l i} => groupDerivative H₀ w Z t i.val k.val
  let D := fun i : {i // P l i} =>
    deriv (shockField γ (-1)) (blendMass (groupWeight H₀ w Z t) m i.val)
  have he : (fun i : {i // P l i} => deriv (fun s => shockField γ (-1)
      (blendMass (groupWeight H₀ w Z s) m i.val)) t) =
        fun i => (∑ k, r i k * g k) • D i := by
    funext i
    rw [group_shock_deriv hg hc]
    refine congrArg (fun c : ℝ => c • D i) ?_
    symm
    apply Fintype.sum_of_injective (fun k : {k // P l k} => k.val) Subtype.val_injective
    · intro k hk
      rw [hz i.val i.property k (fun h => hk ⟨⟨k,h⟩,rfl⟩),zero_mul]
    · exact fun _ => rfl
  apply Eq.trans _ (cutAverage_expand g (fun i x => leafShape φ (w^5) (x-v.1.1 i.val)) A D r)
  rw [← he]
  rfl

end Glass.LeafTable
