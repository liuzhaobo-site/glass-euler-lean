import Next.OrdinaryRegular
import Next.BlendedLabels
import Next.GroupSpeed
import Next.WeightedColumns
import Next.PointDensity

/-! The product q_l D_I has a uniform modulus even at zero total mass.
Only reflexivity at the selected index is needed here. -/
noncomputable section
open Set MeasureTheory
open scoped Classical NNReal Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ r δ C w : ℝ} {φ H₀ : ℝ → ℝ} {L N : ℕ}
    {κ ν : Type} [Fintype κ] [Fintype ν]

private theorem paid_difference {A B J K d : ℝ} {F G : GasMatrix}
    (hK : 0 ≤ K)
    (ha : |A| ≤ K) (hb : |A-B| ≤ K*d)
    (hg : ‖G‖ ≤ J) {T : ℝ} (hf : ‖F-G‖ ≤ T*d) :
    ‖A • F - B • G‖ ≤ (K*T + K*J)*d := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (A • G) _).trans ?_
  rw [← smul_sub,← sub_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul ha hf (norm_nonneg _) hK)
    (mul_le_mul hb hg (norm_nonneg _) ((abs_nonneg _).trans hb))).trans_eq (by ring)

theorem SliceRange.payment_lip (h : SliceRange γ (reference γ) r δ C)
    (L : ℕ) (κ : Type) [Fintype κ]
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < meshWidth 0 N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Z t (S : Finset κ) (P : CutPattern L),
      ∀ v ∈ localDomain γ r δ L κ (Fin (10*N)),
      ∀ u ∈ localDomain γ r δ L κ (Fin (10*N)),
      ∀ x l d, P l l →
        ‖snapshotPayment γ H₀ φ Z S P t v x l d -
          snapshotPayment γ H₀ φ Z S P t u x l d‖ ≤ K * dist v u := by
  let w := meshWidth 0 N
  let Y := meshCenter N
  obtain ⟨B,hB,hb⟩ := group_speed_regular L hg hc hw
  obtain ⟨J,hJ,hj⟩ := h.ordinary_regular L κ (Fin (10*N)) hg hc hφ hw hB
  obtain ⟨K,hK,hk⟩ := leaf_uniform hφ hw
  have hJ' := zero_le_one.trans hJ
  let T := 3*(L:ℝ)*(J+L)*L+(J+L)*J
  have hT : 0 ≤ T := by unfold T; positivity
  refine ⟨K*T+K*J,by positivity,?_⟩
  intro Z t S P v hv u hu x l d hl
  let X := snapshotMatrix γ H₀ φ w Z Y S t
  let m := fun (a : SliceState L κ (Fin (10*N))) (i : Fin L) => max (a.2.1 (la i)) 0
  let g := fun a (i : {i // P l i}) => m a i.val
  let D := fun a (i : Fin L) => deriv (fun s =>
    shockField γ (-1) (blendMass (groupWeight H₀ w Z s) (m a) i)) t
  let A := fun a (i : {i // P l i}) =>
    ordinaryColumn (X a) (shapeAt φ w Y a (la i.val)) (D a i.val)
  let e : {i // P l i} := ⟨l,hl⟩
  let F := fun a => ∑ i, massRatio (g a) e i • A a i
  let f := fun (a : SliceState L κ (Fin (10*N))) => shapeAt φ w Y a (la l) x
  have hv' := hv.1.trans h.small
  have hu' := hu.1.trans h.small
  have hm (i) : m v i ∈ Icc (0:ℝ) 1 := clipped_bound v hv' (la i)
  have hn (i) : m u i ∈ Icc (0:ℝ) 1 := clipped_bound u hu' (la i)
  have hmn (i) : |m v i - m u i| ≤ dist v u := clipped_dist v u (la i)
  have ha (i : {i // P l i}) :
      ‖A v i‖ ≤ J ∧ ‖A u i‖ ≤ J ∧ ‖A v i - A u i‖ ≤ J*dist v u := by
    have h₁ := Icc_subset_Icc_right hv' (sliceMass_bounds (w := w) hc Z S t v (la i.val))
    have h₂ := Icc_subset_Icc_right hu' (sliceMass_bounds (w := w) hc Z S t u (la i.val))
    have h' := hb Z t (m v) (m u) i.val _ dist_nonneg hm hn hmn h₁ h₂
    exact hj Z Y S t v hv u hu (la i.val) (D v i.val) (D u i.val) h'.1 h'.2.1 h'.2.2
  have hcard : (Fintype.card {i // P l i} : ℝ) ≤ L := by
    exact_mod_cast (Fintype.card_le_of_injective Subtype.val
      (Subtype.val_injective (p := P l))).trans_eq (Fintype.card_fin L)
  have hF : ‖F v - F u‖ ≤ T*dist v u :=
    massRatio_sum_lip (m := g v) (n := g u) (A := A v) (B := A u) hcard hJ dist_nonneg
      (fun i => hm i.val) (fun i => hn i.val) (fun i => hmn i.val)
      (fun i => (ha i).1) (fun i => (ha i).2.2) e
  have hG : ‖F u‖ ≤ J :=
    (massRatio_sum_bound (m := g u) (D := A u) (fun i => (hn i.val).1)
      (fun i => (ha i).2.1) e).trans (mul_le_of_le_one_left hJ' (hn l).2)
  have hk' := hk (la l : Labels (Fin L) κ (Fin (10*N)))
  have hf : |f v - f u| ≤ K*dist v u := by
    refine (hk'.2 _ _).trans (mul_le_mul_of_nonneg_left ?_ hK)
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact centreAt_dist Y v u (la l)
  simp only [snapshotPayment,slicePayment_ratio γ H₀ φ Z P t _ _ x l d hl]
  by_cases hx : x ∈ meshCell 0 N d.val
  · simp only [indicator_of_mem hx]
    exact paid_difference (A := f v) (B := f u) (F := F v) (G := F u)
      hK (hk'.1 _) hf hG hF
  simp only [indicator_of_notMem hx,sub_self,norm_zero]
  positivity

end Glass.LeafTable
