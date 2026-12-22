import Next.LeftVelocity

/-! §8.1. Uniform dependence of the speed correction from preceding
envelopes, with the cut pattern and active set fixed. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ w : ℝ} {φ H₀ : ℝ → ℝ}

theorem priorCost_lip (L : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν]
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ)
      (P : CutPattern L) (t : ℝ) (v v' : SliceState L κ ν),
      positiveTotal v.2.1 ≤ 1 → positiveTotal v'.2.1 ≤ 1 → ∀ l,
        |priorCost γ H₀ φ w Z Y S P t v l - priorCost γ H₀ φ w Z Y S P t v' l| ≤
          A * dist v v' := by
  obtain ⟨D,hD,hd⟩ := correctionDensity_lip (L := L) (κ := κ) (ν := ν) hg hc hφ hw
  obtain ⟨K,hK,hb⟩ := correctionDensity_bound (L := L) (κ := κ) (ν := ν) hg hc hφ hw
  refine ⟨D + K * (L * 2), by positivity, ?_⟩
  intro Z Y S P t v v' hv hv' l
  have he (F : (Fin L → ℝ) → ℝ) (h : LipschitzWith 1 F) :
      |F v.1.1 - F v'.1.1| ≤ dist v v' := by
    rw [← Real.dist_eq]
    have hi : dist v.1.1 v'.1.1 ≤ dist v.1 v'.1 := le_max_left _ _
    exact (h.dist_le_mul _ _).trans (by
      simpa only [NNReal.coe_one,one_mul] using hi.trans
        (show dist v.1 v'.1 ≤ dist v v' from le_max_left _ _))
  let a := fun (X : Fin L → ℝ) => leftEdge w P X
  let b := fun (X : Fin L → ℝ) i => min (rightEdge w P X i) (leftEdge w P X l)
  have hsum : (∑ i, (|a v.1.1 i - a v'.1.1 i| + |b v.1.1 i - b v'.1.1 i|)) ≤
      (L * 2 : ℝ) * dist v v' := by
    calc
      _ ≤ ∑ _ : Fin L, (dist v v' + dist v v') := by
        apply Finset.sum_le_sum
        intro i _
        exact add_le_add (he _ (leftEdge_lip w P i))
          ((abs_min_sub_min_le_max _ _ _ _).trans
            (max_le (he _ (rightEdge_lip w P i)) (he _ (leftEdge_lip w P l))))
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        mul_assoc,two_mul]
  have hi := correctionDensity_integrable hφ hw γ H₀ Z Y S t
  refine (intervalUnion_stable (hi v) (hi v') hK (hb Z Y S t v hv)
    (a v.1.1) (b v.1.1) (a v'.1.1) (b v'.1.1)).trans ?_
  rw [add_mul,mul_assoc K]
  exact add_le_add (hd Z Y S t v v' hv hv') (mul_le_mul_of_nonneg_left hsum hK)

variable {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]

theorem priorCost_eq (hg : 1 < γ) (H₀ H₀' φ : ℝ → ℝ) (w : ℝ)
    (Z Z' : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (P : CutPattern L) (t t' : ℝ)
    (v : SliceState L κ ν) (l : Fin L) :
    priorCost γ H₀ φ w Z Y S P t v l = priorCost γ H₀' φ w Z' Y S P t' v l := by
  exact congrArg (fun f : ℝ → ℝ => ∫ x in prior w P v.1.1 l, f x)
    (funext (correctionDensity_eq (φ := φ) hg H₀ H₀' w Z Z' Y S t t' v))

theorem priorCost_continuous (hg : 1 < γ) (H₀ φ : ℝ → ℝ) (w : ℝ)
    (Y : ν → ℝ) (S : Finset κ) (P : CutPattern L) (v : SliceState L κ ν) (l : Fin L) :
    Continuous (fun q : (Fin L → ℝ) × ℝ => priorCost γ H₀ φ w q.1 Y S P q.2 v l) :=
  continuous_const.congr fun q => priorCost_eq hg H₀ H₀ φ w 0 q.1 Y S P 0 q.2 v l

end Glass.LeafTable
