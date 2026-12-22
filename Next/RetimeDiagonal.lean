import Next.GasVelocity

/-! §6.2. Compare two characteristic solutions using a common time
coordinate. The speed and source term acquire the same factor. -/
namespace Glass.Tilt

theorem retime_diagonal {γ d r x₀ : ℝ} {S : ℝ → ℝ}
    {z : Bool → Plane → ℝ} {p : Plane}
    (h : diagonalAt (gasVelocity γ d S) z
      (p.1+(d-r)*(p.2-x₀),p.2))
    (hd : ∀ i, validArgs γ d S i (pointArgs z i (p.1+(d-r)*(p.2-x₀),p.2)))
    (hr : ∀ i, validArgs γ r S i (pointArgs z i (p.1+(d-r)*(p.2-x₀),p.2))) :
    diagonalAt (gasVelocity γ r S)
      (fun i w => z i (w.1+(d-r)*(w.2-x₀),w.2)) p := by
  let φ : Plane → Plane := fun w => (w.1+(d-r)*(w.2-x₀),w.2)
  have hc : ContDiffAt ℝ 1 φ p := by unfold φ; fun_prop
  have ht : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hx : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hφ := (ht.add ((hx.sub_const x₀).const_mul (d-r))).prodMk hx
  have hD (v : Plane) : fderiv ℝ φ p v = (v.1+(d-r)*v.2,v.2) :=
    DFunLike.congr_fun hφ.fderiv v
  intro i
  let u := pointArgs z i (φ p)
  let A := slopeTime γ d S i u
  let B := slopeTime γ r S i u
  let C := beta γ * deriv S u.1 / 2 * (u.2.1-u.2.2)
  have hA : A ≠ 0 := (hd i).2.ne'
  have hB : B ≠ 0 := (hr i).2.ne'
  have hab : B + (d-r) = A := by unfold A B slopeTime; ring
  have hs : A/B * (1/A) = 1/B := by field_simp
  have hdir : fderiv ℝ φ p (1,1/B) = (A/B) • ((1,1/A) : Plane) := by
    rw [hD]
    refine Prod.ext ?_ ?_
    · change 1+(d-r)*(1/B) = A/B*1
      rw [mul_one,← mul_div_assoc,mul_one,← hab,add_div,div_self hB]
    · exact hs.symm
  have hz : ContDiffAt ℝ 1 (z i) (φ p) := (h i).1
  have he : fderiv ℝ (z i) (φ p) (1,1/A) = 1/A*C := (h i).2
  refine ⟨hz.comp p hc,?_⟩
  change fderiv ℝ (z i ∘ φ) p (1,1/B) = 1/B*C
  rw [fderiv_comp p (hz.differentiableAt one_ne_zero) (hc.differentiableAt one_ne_zero),
    ContinuousLinearMap.comp_apply,hdir,map_smul,he,smul_eq_mul,← mul_assoc,hs]

end Glass.Tilt
