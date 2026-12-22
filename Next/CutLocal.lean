import Next.OrdinaryRegular
import Next.CutExpansion
import Next.WeightedColumns
import Next.GroupVanishing
import Next.BlendedLabels
import Next.PrincipalInputs

/-! §§7.3, 8.4. Stability of the cut contribution per unit mass on a
fixed pattern, including its boundary and groups of zero total mass. -/

open Set
open scoped Classical Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ r δ C w : ℝ} {φ H₀ : ℝ → ℝ}

theorem SliceRange.cut_lip (h : SliceRange γ (reference γ) r δ C)
    (L : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν]
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (t : ℝ)
      (P : CutPattern L) (l : Fin L),
      (∀ i k, P l i → ¬P l k → groupDerivative H₀ w Z t i k = 0) →
      ∀ v ∈ localDomain γ r δ L κ ν, ∀ u ∈ localDomain γ r δ L κ ν,
      ‖sliceCut γ H₀ φ w Z Y P t v (snapshotMatrix γ H₀ φ w Z Y S t v) l -
        sliceCut γ H₀ φ w Z Y P t u (snapshotMatrix γ H₀ φ w Z Y S t u) l‖ ≤
        K * dist v u := by
  obtain ⟨B,hB,hb⟩ := principal_inputs hg (max L 1)
  obtain ⟨J,hJ,hj⟩ := h.ordinary_regular L κ ν hg hc hφ hw hB
  obtain ⟨M,hM,hm⟩ := groupDerivative_bound hc hw
  let Q := max 1 (M * J)
  have hQ : 1 ≤ Q := le_max_left _ _
  have hQ' := zero_le_one.trans hQ
  refine ⟨L * (3*L*(Q+L)*L + (Q+L)*Q),by positivity,?_⟩
  intro Z Y S t P l hz v hv u hu
  let X := snapshotMatrix γ H₀ φ w Z Y S t
  let z := fun (a : SliceState L κ ν) (i : Fin L) => sliceMass H₀ w Z S t a (la i)
  let g := fun (a : SliceState L κ ν) (i : {i // P l i}) => max (a.2.1 (la i.val)) 0
  let A := fun (a : SliceState L κ ν) (i : Fin L) =>
    ordinaryColumn (X a) (shapeAt φ w Y a (la i)) (deriv (shockField γ (-1)) (z a i))
  let W := fun (a : SliceState L κ ν) (i k : {i // P l i}) =>
    groupDerivative H₀ w Z t i.val k.val • A a i.val
  have hv' := hv.1.trans h.small
  have hu' := hu.1.trans h.small
  have ha (i : Fin L) : ‖A v i‖ ≤ J ∧ ‖A u i‖ ≤ J ∧ ‖A v i - A u i‖ ≤ J * dist v u := by
    have hd : |z v i - z u i| ≤ ((max L 1 : ℕ) : ℝ) * dist v u := by
      simpa only [Nat.cast_max,Nat.cast_one] using sliceMass_sub_le hc w Z S t v u (la i)
    have hs := hb (-1) (Or.inl rfl) _ (Or.inr rfl) (z v i)
      (Icc_subset_Icc_right hv' (sliceMass_bounds (w := w) hc Z S t v (la i))) (z u i)
      (Icc_subset_Icc_right hu' (sliceMass_bounds (w := w) hc Z S t u (la i))) _ dist_nonneg hd
    exact hj Z Y S t v hv u hu (la i) _ _ hs.1 hs.2.1 hs.2.2
  have hL : (Fintype.card {i // P l i} : ℝ) ≤ L := by
    have hh := Fintype.card_le_of_injective (fun i : {i // P l i} => i.val) Subtype.val_injective
    rw [Fintype.card_fin] at hh
    exact_mod_cast hh
  have ex (a : SliceState L κ ν) : sliceCut γ H₀ φ w Z Y P t a (X a) l =
      ∑ i, ∑ k, massRatio (g a) i k • W a i k := by
    rw [sliceCut_expand hg hc Z w t a Y φ (X a) P l (fun i hi k => hz i k hi)]
    simp only [mul_smul]
    rfl
  rw [ex v,ex u]
  refine massRatio_double_lip (m := g v) (n := g u) (A := W v) (B := W u) hL hQ dist_nonneg
    (fun i => clipped_bound v hv' (la i.val)) (fun i => clipped_bound u hu' (la i.val))
    (fun i => clipped_dist v u (la i.val)) ?_ ?_
  · intro i k
    unfold W
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul (hm Z t i.val k.val) (ha i.val).1 (norm_nonneg _) hM.le).trans
      (le_max_right _ _)
  · intro i k
    unfold W
    rw [← smul_sub,norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul (hm Z t i.val k.val) (ha i.val).2.2 (norm_nonneg _) hM.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

end Glass.LeafTable
