import Next.OrdinaryRegular
import Next.PrincipalInputs
import Next.BlendedLabels
import Next.WeightedColumns
import Next.ColumnExpand

/-! Principal columns for either family: the estimate retains the contribution
from all other labels through the shock derivative. -/
noncomputable section
open Set MeasureTheory
open scoped Classical NNReal Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ r δ C w : ℝ} {φ H₀ : ℝ → ℝ} {L N : ℕ}
    {κ ν : Type} [Fintype κ] [Fintype ν]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def familyColumn (γ ε : ℝ) (p : ι → ι → ℝ) (f : ι → Labels (Fin L) κ ν)
    (φ : ℝ → ℝ) (w : ℝ) (Y : ν → ℝ) (v : SliceState L κ ν) (A : ℝ → GasMatrix) :=
  principalColumn γ ε A p (fun i => max (v.2.1 (f i)) 0)
    (fun i => shapeAt φ w Y v (f i))

theorem SliceRange.principal_lip (h : SliceRange γ (reference γ) r δ C)
    (L : ℕ) (κ ν ι : Type) [Fintype κ] [Fintype ν] [Fintype ι] [DecidableEq ι]
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (t : ℝ),
      ∀ v ∈ localDomain γ r δ L κ ν, ∀ u ∈ localDomain γ r δ L κ ν,
      ∀ ε : ℝ, ε = -1 ∨ ε = 1 → ∀ p : ι → ι → ℝ, (∀ i j, p i j ∈ Icc (0:ℝ) 1) →
      ∀ f : ι → Labels (Fin L) κ ν, Function.Injective f → ∀ l : ι,
      ‖familyColumn γ ε p f φ w Y v (snapshotMatrix γ H₀ φ w Z Y S t v) l -
        familyColumn γ ε p f φ w Y u (snapshotMatrix γ H₀ φ w Z Y S t u) l‖ ≤ K * dist v u := by
  obtain ⟨B,hB,hb⟩ := principal_inputs hg (Fintype.card ι)
  obtain ⟨J,hJ,hj⟩ := h.ordinary_regular L κ ν hg hc hφ hw hB
  obtain ⟨M,_,hm⟩ := h.inverse_bound
  have hJ' : 0 ≤ J := zero_le_one.trans hJ
  refine ⟨J + (Fintype.card ι : ℝ)*(2*J),by positivity,?_⟩
  intro Z Y S t v hv u hu ε he p hp f hf l
  let X := snapshotMatrix γ H₀ φ w Z Y S t
  let m := fun (a : SliceState L κ ν) (i : ι) => max (a.2.1 (f i)) 0
  let z := fun a => blendMass p (m a)
  let A := fun (a : SliceState L κ ν) (R : ℝ → GasMatrix) (i : ι) =>
    ordinaryColumn (X a) (shapeAt φ w Y a (f i)) (R (z a i))
  have hv' := hv.1.trans h.small
  have hu' := hu.1.trans h.small
  have hreg (R : ℝ → GasMatrix) (hR : R = shockField γ ε ∨ R = deriv (shockField γ ε))
      (i : ι) : ‖A v R i‖ ≤ J ∧ ‖A u R i‖ ≤ J ∧ ‖A v R i - A u R i‖ ≤ J * dist v u := by
    have hb' := hb ε he R hR (z v i) (blended_bounds hp hf v hv' i) (z u i)
      (blended_bounds hp hf u hu' i) _ dist_nonneg (blended_dist hp hf v u i)
    exact hj Z Y S t v hv u hu (f i) _ _ hb'.1 hb'.2.1 hb'.2.2
  let D := deriv (shockField γ ε)
  have ex (a : SliceState L κ ν) (ha : a ∈ localDomain γ r δ L κ ν) :
      familyColumn γ ε p f φ w Y a (X a) l =
        A a (shockField γ ε) l + ∑ i, (m a i * p i l) • A a D i := by
    have hs (i) := leafShape_translate hφ (widthAt_pos hw (f i)) (centreAt Y a (f i))
    have hx := hm hc hφ hw Z Y S t a ha.1 ha.2
    exact principalColumn_expand hg ε p (m a) (fun i => shapeAt φ w Y a (f i)) l
      (fun i => (hs i).2.2.2.1) (fun i => (hs i).2.1)
      (h.matrix_cont hc hφ hw Z Y S t a ha.1 ha.2)
      (fun x => (hx x).1) (fun x => (hx x).2.1) (fun x => (hx x).2.2)
  have hd := hreg D (Or.inr rfl)
  rw [ex v hv,ex u hu,add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((hreg _ (Or.inl rfl) l).2.2)
    (weighted_columns_change (p := fun i => p i l) (m := m v) (n := m u)
      (A := A v D) (B := A u D) hJ' dist_nonneg (fun i => hp i l)
      (fun i => clipped_bound v hv' (f i)) (fun i => clipped_bound u hu' (f i))
      (fun i => clipped_dist v u (f i)) (fun i => (hd i).1) (fun i => (hd i).2.2)))

end Glass.LeafTable
