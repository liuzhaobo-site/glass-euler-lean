import Next.WindowNorm
import Paper.Sections.MeanTrace
import Paper.Sections.SliceLimit

open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass

theorem window_entropy {γ L ρ : ℝ} {p : State} {f : Profile} {g : ℕ → Profile}
    (hg : 1 < γ) (hL : 0 < L) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u})
    (hf : Near L p ρ f) (hv : ∀ n, Near L p ρ (g n))
    (ht : Tendsto (fun n => l1 L (g n) f) atTop (𝓝 0)) :
    let E := fun n y => entropy γ (g n (L*y)) - entropy γ (f (L*y))
    (∀ n, Integrable (E n) (dx 1)) ∧
    Tendsto (fun n => ∫ y, |E n y| ∂dx 1) atTop (𝓝 0) := by
  intro E
  have hd : ContDiffOn ℝ 1 (entropy γ) {u | Physical γ u} :=
    (entropy_smooth hg).of_le (by decide)
  obtain ⟨M,hM⟩ := ((hd.locallyLipschitzOn (physical_convex hg)).mono
    hk).exists_lipschitzOnWith_of_compact (isCompact_closedBall p ρ)
  let W := fun (u : Profile) y => u (L*y)
  have hw {u : Profile} (h : Near L p ρ u) : Near 1 p ρ (W u) :=
    window_near (U := fun _ => u) hL h
  have hb {u : Profile} (h : Near L p ρ u) : ∀ᵐ y ∂dx 1, W u y ∈ closedBall p ρ := by
    simpa only [mem_closedBall,dist_eq_norm] using near_ae hr.le (hw h)
  have hi (n : ℕ) : Integrable (E n) (dx 1) :=
    (local_entropy_integrable hg hk (hw (hv n)).1 (hb (hv n))).sub
      (local_entropy_integrable hg hk (hw hf).1 (hb hf))
  refine ⟨hi,?_⟩
  have ht' : Tendsto (fun n => l1 1 (W (g n)) (W f)) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => L⁻¹ * l1 L (g n) f) atTop (𝓝 0) := by
      simpa using ht.const_mul L⁻¹
    apply hh.congr
    intro n
    have hx (x : ℝ) : x/L⁻¹ = L*x := by rw [div_inv_eq_mul,mul_comm]
    simpa only [inv_mul_cancel₀ hL.ne',hx,W] using (scale_l1 (L := L) (inv_pos.mpr hL) (g n) f).symm
  refine squeeze_zero (fun n => integral_nonneg (fun y => abs_nonneg _)) ?_
    (show Tendsto (fun n => (M:ℝ)*l1 1 (W (g n)) (W f)) atTop (𝓝 0) by
      simpa using ht'.const_mul (M:ℝ))
  intro n
  rw [l1, ← integral_const_mul]
  refine integral_mono_ae (hi n).abs ((((hw (hv n)).1.sub (hw hf).1).norm).const_mul _) ?_
  filter_upwards [hb (hv n),hb hf] with y hy hz
  exact hM.norm_sub_le hy hz

end Glass
