import Next.ProfileDiagonal
import Next.TiltMaximum

/-! Along the z characteristic, the speed discrepancy multiplies
only the spatial derivative of the comparison solution w. -/
namespace Glass.Tilt

theorem pair_difference {F : Velocities} {z w : Bool → Plane → ℝ} {p : Plane}
    {i : Bool} {A J : ℝ} (hz : diagonalAt F z p) (hw : diagonalAt F w p)
    (ha : 0 ≤ A) (hJ : 0 ≤ J)
    (hf : ∀ x y, dist (F i x) (F i y) ≤ A * dist x y)
    (hj : |fderiv ℝ (w i) p (0,1)| ≤ J)
    (hm : |z (!i) p-w (!i) p| ≤ |z i p-w i p|) :
    let s₀ := (F i (pointArgs z i p)).1
    |fderiv ℝ (fun q => z i q - w i q) p (1,s₀)| ≤ (A*(1+J))*|z i p-w i p| := by
  intro s₀
  let s₁ := (F i (pointArgs w i p)).1
  have hargs : dist (pointArgs z i p) (pointArgs w i p) ≤ |z i p - w i p| := by
    simp only [pointArgs,Prod.dist_eq,Real.dist_eq,sub_self,abs_zero,max_le_iff]
    exact ⟨abs_nonneg _,le_rfl,hm⟩
  have hF := (hf (pointArgs z i p) (pointArgs w i p)).trans
    (mul_le_mul_of_nonneg_left hargs ha)
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq] at hF
  have hspeed : |s₀-s₁| ≤ A*|z i p-w i p| := hF.1
  have hdir : fderiv ℝ (w i) p (1,s₀) = (F i (pointArgs w i p)).2 +
      (s₀-s₁) * fderiv ℝ (w i) p (0,1) := by
    rw [show ((1,s₀) : Plane) = (1,s₁) + (s₀-s₁) • ((0,1) : Plane) by
      ext <;> simp <;> ring, map_add,map_smul,smul_eq_mul,(hw i).2]
  change |fderiv ℝ (z i - w i) p (1,s₀)| ≤ _
  rw [fderiv_sub ((hz i).1.differentiableAt one_ne_zero)
    ((hw i).1.differentiableAt one_ne_zero)]
  change |fderiv ℝ (z i) p (1,s₀) - fderiv ℝ (w i) p (1,s₀)| ≤ _
  rw [(hz i).2,hdir,← sub_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have hprod := (mul_le_mul_of_nonneg_left hj (abs_nonneg (s₀-s₁))).trans
    (mul_le_mul_of_nonneg_right hspeed hJ)
  exact (add_le_add hF.2 hprod).trans_eq (by ring)

end Glass.Tilt
