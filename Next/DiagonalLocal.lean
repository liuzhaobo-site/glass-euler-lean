import Next.ProfileDiagonal

open Set
namespace Glass.Tilt
variable {h M A : ℝ} {X : Labels} {w : Bool → ℝ → ℝ} {F : Velocities}

theorem trajectoryEq.departure (hq : trajectoryEq h w F X) (hx : admissible M X)
    (ha : 0 < A) (hF : ∀ i p, ‖F i p‖ ≤ A) (i : Bool) (p : ℝ × ℝ)
    (ht : p.1 ∈ Icc (-h) h) :
    |p.2 - (labelMap X i p).2| ≤ A*|p.1| ∧
    |profile X i p - w i (labelMap X i p).2| ≤ A*|p.1| := by
  let x := (labelMap X i p).2
  have hb : ‖∫ s in (0:ℝ)..p.1, transported F X i (s,x)‖ ≤ A*|p.1| := by
    simpa only [sub_zero] using (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := A) (a := 0) (b := p.1) (f := fun s => transported F X i (s,x))
      (fun s _ => hF i (localArgs X i (s,x))))
  have he := hq.orbit_eq i ht x
  have h₀ : flowX X i (p.1,x) = p.2 := congrArg Prod.snd (hx.spaceMap_labelMap i p)
  rw [← sub_eq_iff_eq_add'.mpr he] at hb
  simp only [orbit,h₀,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,
    max_le_iff] at hb
  exact hb

theorem trajectoryEq.profile_displacement (hq : trajectoryEq h w F X) (hx : admissible M X)
    (ha : 0 < A) (hm : 1 ≤ M) (hF : ∀ i p, ‖F i p‖ ≤ A)
    (hw : ∀ i, ContDiff ℝ 1 (w i)) (hdw : ∀ i x, ‖fderiv ℝ (w i) x‖ ≤ M-1)
    (i : Bool) (p : ℝ × ℝ) (ht : p.1 ∈ Icc (-h) h) :
    |profile X i p - w i p.2| ≤ M*A*|p.1| := by
  let x := (labelMap X i p).2
  obtain ⟨h₁,h₂⟩ := hq.departure hx ha hF i p ht
  have h₃ := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hw i).differentiable one_ne_zero z) (fun z _ => hdw i z)
    (mem_univ x) (mem_univ p.2)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm (w i p.2)] at h₃
  refine (abs_sub_le _ (w i x) _).trans ?_
  exact (add_le_add h₂ (h₃.trans (mul_le_mul_of_nonneg_left h₁
    (sub_nonneg.mpr hm)))).trans_eq (by ring)

/-- A common two-sided time strip for any two initial profiles with the
same first derivative bound. The moduli of continuity do not set the time step. -/
theorem diagonal_local (ha : 0 < A) (hm : 1 ≤ M)
    (hf : ∀ i, ContDiff ℝ 1 (F i)) (hv : ∀ i, UniformContinuous (fderiv ℝ (F i)))
    (hF : ∀ i p, ‖F i p‖ ≤ A) (hd : ∀ i p, ‖fderiv ℝ (F i) p‖ ≤ A) :
    ∃ h : ℝ, 0 < h ∧ ∀ w : Bool → ℝ → ℝ,
      (∀ i, ContDiff ℝ 1 (w i)) → (∀ i, UniformContinuous (fderiv ℝ (w i))) →
      (∃ B : ℝ, ∀ i x, |w i x| ≤ B) → (∀ i x, ‖fderiv ℝ (w i) x‖ ≤ M-1) →
      ∃ z : Bool → ℝ × ℝ → ℝ, (∀ i x, z i (0,x) = w i x) ∧
        ∀ p : ℝ × ℝ, p.1 ∈ Ioo (-h) h → diagonalAt F z p ∧
          ∀ i, |z i p - w i p.2| ≤ M*A*|p.1| := by
  have hm' := zero_lt_one.trans_le hm
  let h := (1/2)/(A*(8*M+3))
  have hh : 0 < h := by unfold h; positivity
  have hs : A*(8*M+3)*h ≤ 1/2 := by
    unfold h
    rw [mul_comm,div_mul_cancel₀ _ (by positivity : A*(8*M+3) ≠ 0)]
  refine ⟨h,hh,?_⟩
  intro w hw hu hb hdw
  obtain ⟨X,P,hx,hp,hq,_,ht⟩ := short_flow ha hm hh hs hw hu hb hdw hf hv hF hd
  refine ⟨profile X,hq.initial hh.le hx,?_⟩
  intro p hpt
  exact ⟨ht.diagonal hx hp p hpt,
    fun i => hq.profile_displacement hx ha hm hF hw hdw i p (Ioo_subset_Icc_self hpt)⟩

end Glass.Tilt

