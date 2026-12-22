import Next.SlicePairs
import Paper.Sections.MassRatio

/-! §§7.3, 8.4. Expand the payment in (7.6) using the regular mass
ratios. The identity also holds for a group of total mass zero. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem cutAverage_ratio {ι : Type} [Fintype ι] (m : ι → ℝ) (p : ι → ℝ → ℝ)
    (A : ℝ → GasMatrix) (T : ι → GasMatrix) (l : ι) (x : ℝ) :
    (m l * p l x) • cutAverage m (fun i u => m i * p i u) A T =
      p l x • ∑ i, massRatio m l i • ordinaryColumn A (p i) (T i) := by
  have h (i : ι) :
      (∫ u, (m i * p i u) • (A u * T i * (A u)⁻¹)) =
        m i • ordinaryColumn A (p i) (T i) := by
    simp only [ordinaryColumn,mul_smul_comm,smul_mul_assoc,mul_smul,integral_smul]
  simp only [cutAverage,h,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_smul,massRatio,div_eq_mul_inv]
  congr 1
  ring

variable {L N : ℕ} {κ ν : Type}

theorem sliceCut_ratio (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ) (Z : Fin L → ℝ) (Y : ν → ℝ)
    (P : CutPattern L) (t : ℝ) (v : SliceState L κ ν) (A : ℝ → GasMatrix)
    (x : ℝ) (l : Fin L) (hll : P l l) :
    let m := fun i => max (v.2.1 (la i)) 0
    let g := fun i : {i // P l i} => m i.val
    sliceQ φ w Y v (la l) x • sliceCut γ H₀ φ w Z Y P t v A l =
      leafShape φ (w^5) (x-v.1.1 l) • ∑ i : {i // P l i}, massRatio g ⟨l,hll⟩ i •
        ordinaryColumn A (fun u => leafShape φ (w^5) (u-v.1.1 i.val))
          (deriv (fun s => shockField γ (-1) (blendMass (groupWeight H₀ w Z s) m i.val)) t) := by
  intro m g
  exact cutAverage_ratio g (fun i u => leafShape φ (w^5) (u-v.1.1 i.val)) A
    (fun i => deriv (fun s => shockField γ (-1)
      (blendMass (groupWeight H₀ w Z s) m i.val)) t) ⟨l,hll⟩ x

theorem slicePayment_ratio (γ : ℝ) (H₀ φ : ℝ → ℝ) (Z : Fin L → ℝ) (P : CutPattern L)
    (t : ℝ) (v : SliceState L κ (Fin (10*N))) (A : ℝ → GasMatrix)
    (x : ℝ) (l : Fin L) (r : Fin (10*N)) (hll : P l l) :
    let w := meshWidth 0 N
    let m := fun i => max (v.2.1 (la i)) 0
    let g := fun i : {i // P l i} => m i.val
    slicePayment γ H₀ φ Z P t v A x l r =
      (meshCell 0 N r.val).indicator (fun z =>
        leafShape φ (w^5) (z-v.1.1 l) • ∑ i : {i // P l i}, massRatio g ⟨l,hll⟩ i •
          ordinaryColumn A (fun u => leafShape φ (w^5) (u-v.1.1 i.val))
            (deriv (fun s => shockField γ (-1)
              (blendMass (groupWeight H₀ w Z s) m i.val)) t)) x := by
  intro w m g
  by_cases hx : x ∈ meshCell 0 N r.val
  · simp only [slicePayment,Set.indicator_of_mem hx]
    exact sliceCut_ratio γ H₀ φ w Z (meshCenter N) P t v A x l hll
  simp only [slicePayment,Set.indicator_of_notMem hx]

end Glass.LeafTable
