import Next.TiltChart
import Next.FluxLocal

open Metric Real
namespace Glass
variable {γ b : ℝ}

theorem gammaFlux_variation (hg : 1 < γ) (hb : 0 < b) {x u : State}
    (hx : Physical γ x) (hu : Physical γ u) :
    ‖fderiv ℝ (gammaFlux γ b) x - fderiv ℝ (gammaFlux γ b) u‖ ≤
      ‖fderiv ℝ (flux γ) x - fderiv ℝ (flux γ) u‖ := by
  have he : fderiv ℝ (gammaFlux γ b) x - fderiv ℝ (gammaFlux γ b) u =
      (1/chi γ b) • (fderiv ℝ (flux γ) x - fderiv ℝ (flux γ) u) := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [sub_apply,smul_apply,gammaFlux_deriv hx,gammaFlux_deriv hu,
      add_sub_add_left_eq_sub,smul_sub]
  rw [he,norm_smul,Real.norm_of_nonneg (div_pos one_pos (chi_pos hg b)).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_chi_le hg hb)

theorem gammaFlux_near (hg : 1 < γ) {p : State} (hp : Physical γ p) :
    ∃ ρ K a : ℝ, 0 < ρ ∧ 0 < K ∧ 0 < a ∧ ∀ {u : State} {b : ℝ},
    u ∈ closedBall p ρ → 0 < b → b ≤ 1 →
    1 / √(γ*pressure γ u/u 0) < (1-b/32)/chi γ b →
    Function.Injective (fderiv ℝ (gammaFlux γ b) u) ∧
    (∀ w, ‖w‖ ≤ K/b * ‖fderiv ℝ (gammaFlux γ b) u w‖) ∧
    ∀ x ∈ ball u (2*(a*b)), Physical γ x ∧
      ‖fderiv ℝ (gammaFlux γ b) x - fderiv ℝ (gammaFlux γ b) u‖ ≤ b/(2*K) := by
  obtain ⟨r,M,L,hr,hM,hL,hball,hlip⟩ := flux_local hg hp
  let K := 1+16*(M+M*M)
  have hK : 0 < K := by unfold K; positivity
  let a := min (r/4) (1/(4*K*L))
  have ha : 0 < a := by unfold a; positivity
  refine ⟨r/2,K,a,half_pos hr,hK,ha,?_⟩
  intro u b hu hb hb' h
  have hu' : u ∈ closedBall p r := closedBall_subset_closedBall (by linarith) hu
  obtain ⟨hphys,hder⟩ := hball u hu'
  have hc := chi_pos hg b
  have hq := sqrt_pos.mpr (div_pos (mul_pos (zero_lt_one.trans hg) hphys.2) hphys.1)
  have hχ : chi γ b < √(γ * pressure γ u / u 0) := by
    linarith only [(div_lt_div_iff₀ hq hc).mp h,mul_pos hb hq]
  refine ⟨gammaFlux_injective hg hphys hχ,gammaFlux_lower hg hb hb' hphys h hder,?_⟩
  intro x hx
  have hx' : x ∈ closedBall p r := by
    rw [mem_closedBall]
    linarith only [dist_triangle x u p,mem_ball.mp hx,mem_closedBall.mp hu,
      mul_le_of_le_one_right ha.le hb',show a ≤ r/4 from min_le_left _ _]
  have hp' := (hball x hx').1
  refine ⟨hp',(gammaFlux_variation hg hb hp' hphys).trans ((hlip x hx' u hu').trans ?_)⟩
  rw [← dist_eq_norm_sub]
  calc
    _ ≤ L*(2*(a*b)) := mul_le_mul_of_nonneg_left (mem_ball.mp hx).le hL.le
    _ ≤ L*(2*((1/(4*K*L))*b)) := by
      have : a ≤ 1/(4*K*L) := min_le_right _ _
      gcongr
    _ = b/(2*K) := by field_simp; norm_num

end Glass
