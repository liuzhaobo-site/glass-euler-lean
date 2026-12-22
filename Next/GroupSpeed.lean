import Next.GroupDerivative
import Next.GeneratorRegular

/-! §§7.3, 8.4. Stability in the masses of the explicit time derivative
of a grouped shock generator, including zero-mass leaves. -/

open Set Finset
open scoped Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ w : ℝ} {H₀ : ℝ → ℝ}

theorem group_speed_regular (L : ℕ) (hg : 1 < γ) (hc : IsCutProfile H₀) (hw : 0 < w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Z : Fin L → ℝ) (t : ℝ) (m n : Fin L → ℝ) (i : Fin L) (d : ℝ),
      0 ≤ d → (∀ j, m j ∈ Icc (0:ℝ) 1) → (∀ j, n j ∈ Icc (0:ℝ) 1) →
      (∀ j, |m j - n j| ≤ d) → blendMass (groupWeight H₀ w Z t) m i ∈ Icc (0:ℝ) 1 →
      blendMass (groupWeight H₀ w Z t) n i ∈ Icc (0:ℝ) 1 →
      let D := fun a => deriv (fun s => shockField γ (-1)
        (blendMass (groupWeight H₀ w Z s) a i)) t
      ‖D m‖ ≤ K ∧ ‖D n‖ ≤ K ∧ ‖D m - D n‖ ≤ K * d := by
  obtain ⟨B,hB,hb⟩ := groupDerivative_bound hc hw
  obtain ⟨C,hC,hs⟩ := shock_deriv_regular hg
  let R := (L : ℝ) * B
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨R * C + R * (C * L),by positivity,?_⟩
  intro Z t m n i d hd hm hn hmn hmi hni D
  let p := groupWeight H₀ w Z t
  let a := fun f : Fin L → ℝ => ∑ j, groupDerivative H₀ w Z t i j * f j
  let T := fun f => deriv (shockField γ (-1)) (blendMass p f i)
  have he (f) : D f = a f • T f := group_shock_deriv hg hc w Z f i t
  have ha (f : Fin L → ℝ) (b : ℝ) (hf : ∀ j, |f j| ≤ b) : |a f| ≤ R * b := by
    calc
      _ ≤ ∑ _j : Fin L, B * b := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (hb Z t i j) (hf j) (abs_nonneg _) hB.le
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  have ha₁ (f : Fin L → ℝ) (hf : ∀ j, f j ∈ Icc (0:ℝ) 1) : |a f| ≤ R := by
    simpa only [mul_one] using ha f 1 (fun j => (abs_of_nonneg (hf j).1).trans_le (hf j).2)
  have had : |a m - a n| ≤ R * d := by
    simpa only [a,← sum_sub_distrib,← mul_sub] using ha (fun j => m j - n j) d hmn
  have hp (j k : Fin L) : p j k ∈ Icc (0:ℝ) 1 := by
    unfold p groupWeight cutArray
    split
    · exact right_mem_Icc.mpr zero_le_one
    exact cutWeight_range hc _ _ _
  have hblend : |blendMass p m i - blendMass p n i| ≤ (L : ℝ) * d := by
    refine (blendMass_sub_le hp m n i).trans ?_
    exact (sum_le_sum (s := univ) (fun j _ => hmn j)).trans_eq (by simp)
  have hm' := hs (-1) (Or.inl rfl) _ hmi
  have hn' := hs (-1) (Or.inl rfl) _ hni
  have ht : ‖T m - T n‖ ≤ C * ((L : ℝ) * d) :=
    (hm'.2 _ hni).trans (mul_le_mul_of_nonneg_left hblend hC.le)
  have hK : R * C ≤ R * C + R * (C * L) := le_add_of_nonneg_right (by positivity)
  rw [he m,he n,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  refine ⟨(mul_le_mul (ha₁ m hm) hm'.1 (norm_nonneg _) hR).trans hK,
    (mul_le_mul (ha₁ n hn) hn'.1 (norm_nonneg _) hR).trans hK,?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (a n • T m) _).trans ?_
  rw [← sub_smul,← smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul had hm'.1 (norm_nonneg _) (mul_nonneg hR hd))
    (mul_le_mul (ha₁ n hn) ht (norm_nonneg _) hR)).trans_eq (by ring)

end Glass.LeafTable
