import Next.WindowNorm

open MeasureTheory Metric Filter
open scoped Topology
namespace Glass

/-- The acoustic traces on the unit window converge in Euclidean L¹.
The change of variables produces the factor 1/L. -/
theorem window_convergence {γ L ρ : ℝ} {p : State} {f : Profile} {g : ℕ → Profile}
    (_hg : 1 < γ) (hL : 0 < L) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u})
    (hf : Near L p ρ f) (hv : ∀ n, Near L p ρ (g n))
    (ht : Tendsto (fun n => l1 L (g n) f) atTop (𝓝 0)) :
    Integrable (fun y => p2 γ (f (L*y)) - p2 γ p) (dx 1) ∧
    Tendsto (fun n => ∫ y, ‖(p2 γ (g n (L*y)) - p2 γ p) -
      (p2 γ (f (L*y)) - p2 γ p)‖ ∂dx 1) atTop (𝓝 0) := by
  let W := fun (u : Profile) (y : ℝ) => u (L*y)
  have hw {u : Profile} (hu : Near L p ρ u) : Near 1 p ρ (W u) :=
    window_near (U := fun _ => u) hL hu
  obtain ⟨C,hC⟩ := ((soundPair_smooth γ).mono hk).exists_lipschitzOnWith
    (by decide) (convex_closedBall p ρ) (isCompact_closedBall _ _)
  let D : State →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    acousticPair.comp ((EuclideanSpace.proj 0 : State →L[ℝ] ℝ).prod (EuclideanSpace.proj 1))
  have : IsFiniteMeasure (dx 1) := by unfold dx; infer_instance
  have hi {u : Profile} (hu : Near L p ρ u) :
      Integrable (fun y => p2 γ (W u y) - p2 γ p) (dx 1) :=
    (D.integrable_comp (near_map hr (hw hu) hC).1).sub (integrable_const (p2 γ p))
  have hb {u : Profile} (hu : Near L p ρ u) :
      ∀ᵐ y ∂dx 1, W u y ∈ closedBall p ρ := by
    simpa only [mem_closedBall,dist_eq_norm] using near_ae hr.le (hw hu)
  have hs : Tendsto (fun n => l1 1 (W (g n)) (W f)) atTop (𝓝 0) := by
    have he (n : ℕ) : l1 1 (W (g n)) (W f) = L⁻¹ * l1 L (g n) f := by
      have hc (x : ℝ) : x/L⁻¹ = L*x := by rw [div_inv_eq_mul,mul_comm]
      simpa only [W,inv_mul_cancel₀ hL.ne',hc] using scale_l1 (L := L) (inv_pos.mpr hL) (g n) f
    simp_rw [he]
    simpa only [mul_zero] using ht.const_mul L⁻¹
  refine ⟨hi hf,?_⟩
  refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (g := fun n => ‖D‖ * (C:ℝ) * l1 1 (W (g n)) (W f)) ?_ ?_
  · intro n
    unfold l1
    rw [← integral_const_mul]
    apply integral_mono_ae ((hi (hv n)).sub (hi hf)).norm
      ((((hw (hv n)).1.sub (hw hf).1).norm).const_mul _)
    filter_upwards [hb (hv n),hb hf] with y hy hx
    simp only [Pi.sub_apply,sub_sub_sub_cancel_right]
    change ‖D (soundPair γ (W (g n) y)) - D (soundPair γ (W f y))‖ ≤ _
    rw [← map_sub,mul_assoc]
    exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (hC.norm_sub_le hy hx) (norm_nonneg D))
  simpa only [mul_zero] using hs.const_mul (‖D‖ * (C:ℝ))

end Glass
