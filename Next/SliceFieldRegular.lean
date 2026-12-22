import Next.SliceBound
import Next.ShockFieldLip
import Next.BlendDependence

/-! §§7.2, 8.4. Dependence of the instantaneous generators on the
initial centres, time and signed state. The current-state Lipschitz
bound is independent of the cut scale and the choice of principal labels. -/

noncomputable section
open Set
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H₀ : ℝ → ℝ} {γ : ℝ}

section
variable {L : ℕ} {κ ν : Type}

theorem sliceMass_continuous (hc : IsCutProfile H₀) (w : ℝ) (S : Finset κ)
    (i : Labels (Fin L) κ ν) :
    Continuous (fun q : (Fin L → ℝ) × ℝ × SliceState L κ ν =>
      sliceMass H₀ w q.1 S q.2.1 q.2.2 i) := by
  have hm (j : Labels (Fin L) κ ν) :
      Continuous (fun q : (Fin L → ℝ) × ℝ × SliceState L κ ν =>
        max (q.2.2.2.1 j) 0) :=
    ((continuous_apply j).comp continuous_snd.snd.snd.fst).max continuous_const
  rcases i with (l|j)|r
  · have hw : Continuous (fun q : (Fin L → ℝ) × ℝ => groupWeight H₀ w q.1 q.2) :=
      continuous_pi fun a => continuous_pi fun b => groupWeight_continuous hc w a b
    have hp : Continuous (fun q : (Fin L → ℝ) × ℝ × SliceState L κ ν => (q.1,q.2.1)) :=
      continuous_fst.prodMk continuous_snd.fst
    have hv : Continuous (fun q : (Fin L → ℝ) × ℝ × SliceState L κ ν =>
        fun j : Fin L => max (q.2.2.2.1 (la j)) 0) := continuous_pi fun j => hm (la j)
    have hb := (blendMass_continuous l).comp ((hw.comp hp).prodMk hv)
    exact hb
  · by_cases hj : j ∈ S
    · simpa only [sliceMass, Sum.elim_inl, Sum.elim_inr, ite_eq_left hj] using hm (ld j)
    simp only [sliceMass, Sum.elim_inl, Sum.elim_inr, ite_eq_right hj]
    exact continuous_const
  · exact continuous_const

theorem sliceField_continuous (hg : 1 < γ) (hc : IsCutProfile H₀) (w : ℝ)
    (S : Finset κ) (i : Labels (Fin L) κ ν) :
    Continuous (fun q : (Fin L → ℝ) × ℝ × SliceState L κ ν =>
      sliceField γ H₀ w q.1 S q.2.1 q.2.2 i) := by
  have hm := sliceMass_continuous hc w S i
  rcases i with (l|j)|r
  · exact (shockField_smooth hg (-1)).continuous.comp hm
  · exact (shockField_smooth hg 1).continuous.comp hm
  · exact continuous_const

theorem sliceMass_sub_le [Fintype κ] [Fintype ν] (hc : IsCutProfile H₀)
    (w : ℝ) (Z : Fin L → ℝ) (S : Finset κ) (t : ℝ) (v v' : SliceState L κ ν)
    (i : Labels (Fin L) κ ν) :
    |sliceMass H₀ w Z S t v i - sliceMass H₀ w Z S t v' i| ≤
      max (L : ℝ) 1 * dist v v' := by
  have h (j : Labels (Fin L) κ ν) : |max (v.2.1 j) 0 - max (v'.2.1 j) 0| ≤ dist v v' := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [← Real.dist_eq]
    refine (dist_le_pi_dist v.2.1 v'.2.1 j).trans ?_
    exact (show dist v.2.1 v'.2.1 ≤ dist v.2 v'.2 from le_max_left _ _).trans
      (le_max_right _ _)
  have h₀ : 0 ≤ max (L : ℝ) 1 * dist v v' := by positivity
  rcases i with (l|j)|r
  · have hp (a b : Fin L) : groupWeight H₀ w Z t a b ∈ Icc (0:ℝ) 1 := by
      unfold groupWeight cutArray
      split
      · exact right_mem_Icc.mpr zero_le_one
      exact cutWeight_range hc _ _ _
    refine (blendMass_sub_le hp (fun a => max (v.2.1 (la a)) 0)
      (fun a => max (v'.2.1 (la a)) 0) l).trans ?_
    refine (Finset.sum_le_sum fun a _ => h (la a)).trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      mul_le_mul_of_nonneg_right (le_max_left (L : ℝ) 1) (dist_nonneg (x := v) (y := v'))
  · by_cases hj : j ∈ S
    · simp only [sliceMass, Sum.elim_inl, Sum.elim_inr, ite_eq_left hj]
      exact (h (ld j)).trans (le_mul_of_one_le_left dist_nonneg (le_max_right _ _))
    simpa only [sliceMass, Sum.elim_inl, Sum.elim_inr, ite_eq_right hj, sub_self, abs_zero] using h₀
  · simpa only [sliceMass, Sum.elim_inr, sub_self, abs_zero] using h₀

end

theorem sliceField_lip (L : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν]
    (hg : 1 < γ) (hc : IsCutProfile H₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (w : ℝ) (Z : Fin L → ℝ) (S : Finset κ) (t : ℝ)
      (v v' : SliceState L κ ν) (i : Labels (Fin L) κ ν),
      positiveTotal v.2.1 ≤ 1 → positiveTotal v'.2.1 ≤ 1 →
      ‖sliceField γ H₀ w Z S t v i - sliceField γ H₀ w Z S t v' i‖ ≤ K * dist v v' := by
  obtain ⟨C,hC,hf⟩ := shockField_lipschitz_both hg
  refine ⟨C * max (L : ℝ) 1, by positivity, ?_⟩
  intro w Z S t v v' i hv hv'
  have hm := Icc_subset_Icc_right hv (sliceMass_bounds (w := w) hc Z S t v i)
  have hm' := Icc_subset_Icc_right hv' (sliceMass_bounds (w := w) hc Z S t v' i)
  rw [mul_assoc]
  have aux (σ : ℝ) (hσ : σ = -1 ∨ σ = 1) :=
    (hf σ hσ).norm_sub_le hm hm'
  have h := mul_le_mul_of_nonneg_left (sliceMass_sub_le hc w Z S t v v' i) C.coe_nonneg
  rw [← Real.norm_eq_abs] at h
  rcases i with (l|j)|r
  · exact (aux (-1) (Or.inl rfl)).trans h
  · exact (aux 1 (Or.inr rfl)).trans h
  · rw [show sliceField γ H₀ w Z S t v (.inr r) =
        sliceField γ H₀ w Z S t v' (.inr r) from rfl, sub_self, norm_zero]
    positivity

end Glass.LeafTable
