import MeanCovariance12
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
namespace Glass.New12

private theorem state_norm_pair (x y : ℝ) : ‖triple 0 x y‖ ≤ |x|+|y| := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  change (0:ℝ)^2+x^2+y^2 ≤ (|x|+|y|)^2
  nlinarith [sq_abs x,sq_abs y,mul_nonneg (abs_nonneg x) (abs_nonneg y)]

/-- The flux commutator contains only a pressure covariance contribution
and a pure velocity variance contribution. -/
theorem mean_pressure_residual {γ : ℝ} (hg : 1 < γ) {p : State} (hp : Physical γ p) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ r →
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : Profile), Integrable f μ →
      (∀ᵐ x ∂μ, f x ∈ closedBall p ρ) →
      let u := ∫ x, f x ∂μ
      let P := ∫ x, pressure γ (f x) ∂μ
      ‖(∫ x, flux γ (f x) ∂μ)-flux γ u‖ ≤
        C*(ρ*(∫ x, |pressure γ (f x)-P| ∂μ)+(∫ x, (f x 1-u 1)^2 ∂μ)) := by
  obtain ⟨R,hR,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((physical_open hg).mem_nhds hp)
  let m := p 0 / 2
  let d := (γ-1)/2
  let V := |p 1|+1
  let M := (2+d)/m
  let C := (1+V)*M+2
  have hm : 0 < m := by unfold m; exact div_pos hp.1 (by norm_num)
  have hd : 0 < d := by unfold d; linarith
  have hV : 0 < V := by unfold V; positivity
  have hM : 0 < M := by unfold M; positivity
  refine ⟨min R (min m 1),C,by positivity,by unfold C; positivity,?_⟩
  intro ρ hρ hρr μ hμ f hf hb u P
  have hρR := hρr.trans (min_le_left _ _)
  have hρm := hρr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ₁ := hρr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hu : u ∈ closedBall p ρ := (convex_closedBall p ρ).integral_mem isClosed_closedBall hb hf
  have hphys : ∀ᵐ x ∂μ, Physical γ (f x) := hb.mono fun x hx => hball (closedBall_subset_closedBall hρR hx)
  have hF := local_flux_integrable hball hf (hb.mono fun x hx => closedBall_subset_closedBall hρR hx)
  have hi (i : Fin 3) : Integrable (fun x => f x i) μ := (EuclideanSpace.proj i : State →L[ℝ] ℝ).integrable_comp hf
  have he (i : Fin 3) : (∫ x, f x i ∂μ) = u i := (EuclideanSpace.proj i : State →L[ℝ] ℝ).integral_comp_comm hf
  have hcoord (v : State) (hv : v ∈ closedBall p ρ) (i : Fin 3) : |v i-p i| ≤ ρ := by
    have hh := PiLp.norm_apply_le (v-p) i
    change ‖v i-p i‖ ≤ ‖v-p‖ at hh
    rw [Real.norm_eq_abs] at hh
    exact hh.trans (by simpa only [mem_closedBall,dist_eq_norm] using hv)
  have hτ : m ≤ u 0 := by
    have h := abs_le.mp (hcoord u hu 0)
    unfold m at *
    linarith
  have hv : |u 1| ≤ V := by
    have h := abs_sub_le (u 1) (p 1) 0
    simp only [sub_zero] at h
    unfold V
    linarith [hcoord u hu 1]
  have hb' (i : Fin 3) : ∀ᵐ x ∂μ, |f x i| ≤ |p i|+1 := hb.mono fun x hx => by
    have hh := abs_sub_le (f x i) (p i) 0
    simp only [sub_zero] at hh
    linarith [hcoord (f x) hx i]
  have hdev (i : Fin 3) : ∀ᵐ x ∂μ, |f x i-u i| ≤ 2*ρ := hb.mono fun x hx => by
    have hh := abs_sub_le (f x i) (p i) (u i)
    rw [abs_sub_comm (p i) (u i)] at hh
    linarith [hcoord (f x) hx i,hcoord u hu i]
  have hP : Integrable (fun x => pressure γ (f x)) μ := (EuclideanSpace.proj 1 : State →L[ℝ] ℝ).integrable_comp hF
  have hPV : Integrable (fun x => pressure γ (f x)*f x 1) μ := (EuclideanSpace.proj 2 : State →L[ℝ] ℝ).integrable_comp hF
  have hPT := hP.mul_bdd (hi 0).aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hb' 0)
  have hV₂ : Integrable (fun x => (f x 1)^2) μ := by
    simpa only [pow_two] using (hi 1).mul_bdd (hi 1).aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hb' 1)
  obtain ⟨hEq,hflux⟩ := mean_flux_covariance f hf hphys (hm.trans_le hτ) hP hPT hPV hV₂
  let D := ∫ x, |pressure γ (f x)-P| ∂μ
  let W := ∫ x, (f x 1-u 1)^2 ∂μ
  let A := |pressure γ u-P|
  let Q := (∫ x, pressure γ (f x)*f x 1 ∂μ)-P*u 1
  have hD : 0 ≤ D := integral_nonneg fun _ => abs_nonneg _
  have hW : 0 ≤ W := integral_nonneg fun _ => sq_nonneg _
  have hT := centered_bound hP (hi 0) hPT (by simpa only [he] using hdev 0)
  have hQ := centered_bound hP (hi 1) hPV (by simpa only [he] using hdev 1)
  rw [he 0] at hT
  rw [he 1] at hQ
  change |(∫ x, pressure γ (f x)*f x 0 ∂μ)-P*u 0| ≤ 2*ρ*D at hT
  change |Q| ≤ 2*ρ*D at hQ
  change u 0*(pressure γ u-P) = (∫ x, pressure γ (f x)*f x 0 ∂μ)-P*u 0+d*W at hEq
  have hA : m*A ≤ 2*ρ*D+d*W := by
    have hh := abs_add_le ((∫ x, pressure γ (f x)*f x 0 ∂μ)-P*u 0) (d*W)
    rw [← hEq,abs_mul,abs_of_pos (hm.trans_le hτ),abs_of_nonneg (mul_nonneg hd.le hW)] at hh
    exact (mul_le_mul_of_nonneg_right hτ (abs_nonneg _)).trans (hh.trans (add_le_add_left hT _))
  have hAM : A ≤ M*(ρ*D+W) := by
    have h' : A ≤ ((2+d)*(ρ*D+W))/m := (le_div_iff₀ hm).mpr (by
      nlinarith only [hA,mul_nonneg hd.le (mul_nonneg hρ hD),hW])
    exact h'.trans_eq (by unfold M; ring)
  rw [hflux]
  refine (state_norm_pair _ _).trans ?_
  have h2 := abs_add_le Q ((P-pressure γ u)*u 1)
  rw [abs_mul,abs_sub_comm P] at h2
  change |Q+(P-pressure γ u)*u 1| ≤ |Q|+A*|u 1| at h2
  have h3 := h2.trans (add_le_add hQ (mul_le_mul_of_nonneg_left hv (abs_nonneg _)))
  rw [abs_sub_comm P]
  change A+|Q+(P-pressure γ u)*u 1| ≤ C*(ρ*D+W)
  refine (add_le_add_right h3 A).trans ?_
  have h4 := mul_le_mul_of_nonneg_left hAM (show 0 ≤ 1+V by positivity)
  unfold C
  nlinarith only [h4,hW]
end Glass.New12
