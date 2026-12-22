import Next.TiltLocalInverse
import Next.TiltLower

open Filter Real
open scoped Topology ContDiff
namespace Glass
variable {γ b M : ℝ} {u : State}

theorem gammaFlux_regular (hg : 1 < γ) (hu : Physical γ u) (b : ℝ) :
    ContDiffAt ℝ 1 (gammaFlux γ b) u := by
  have hf := (flux_smooth γ).contDiffAt ((physical_open hg).mem_nhds hu)
  have hf' : ContDiffAt ℝ 1 (flux γ) u := hf.of_le (by decide)
  exact contDiffAt_id.add ((contDiffAt_const (c := 1/chi γ b)).smul hf')

theorem chart_norm {f g : State → State} {L : ℝ}
    (hf : ContDiffAt ℝ 1 f u) (hg : ContDiffAt ℝ 1 g (f u))
    (hinv : ∀ᶠ y in 𝓝 (f u), f (g y) = y) (hgu : g (f u) = u)
    (hL : 0 ≤ L) (h : ∀ w : State, ‖w‖ ≤ L * ‖fderiv ℝ f u w‖) :
    ‖fderiv ℝ g (f u)‖ ≤ L := by
  have h₀ := (hf.differentiableAt one_ne_zero).hasFDerivAt
  have h₁ : HasFDerivAt f (fderiv ℝ f u) (g (f u)) := by rw [hgu]; exact h₀
  have hd := h₁.comp (f u) (hg.differentiableAt one_ne_zero).hasFDerivAt
  have hi := hd.unique ((hasFDerivAt_id (f u)).congr_of_eventuallyEq hinv)
  refine ContinuousLinearMap.opNorm_le_bound _ hL ?_
  intro w
  have he : fderiv ℝ f u (fderiv ℝ g (f u) w) = w := DFunLike.congr_fun hi w
  simpa only [he] using h (fderiv ℝ g (f u) w)

theorem gammaFlux_chart (hg : 1 < γ) (hb : 0 < b) (hb' : b ≤ 1) (hu : Physical γ u)
    (h : 1 / √(γ*pressure γ u/u 0) < (1-b/32)/chi γ b)
    (hM : ‖fderiv ℝ (flux γ) u‖ ≤ M) :
    ∃ g : State → State, ContDiffAt ℝ 1 g (gammaFlux γ b u) ∧
      (∀ᶠ x in 𝓝 u, g (gammaFlux γ b x) = x) ∧
      (∀ᶠ y in 𝓝 (gammaFlux γ b u), gammaFlux γ b (g y) = y) ∧
      ‖fderiv ℝ g (gammaFlux γ b u)‖ ≤ (1+16*(M+M*M))/b := by
  have hc := chi_pos hg b
  have ha := sqrt_pos.mpr (div_pos (mul_pos (zero_lt_one.trans hg) hu.2) hu.1)
  have hχ : chi γ b < √(γ * pressure γ u / u 0) := by
    have h' := (div_lt_div_iff₀ ha hc).mp h
    linarith only [h',mul_pos hb ha]
  have hf := gammaFlux_regular hg hu b
  obtain ⟨g,hg',hl,hr⟩ := local_chart hf (gammaFlux_injective hg hu hχ)
  have hm := (norm_nonneg _).trans hM
  exact ⟨g,hg',hl,hr,chart_norm hf hg' hr hl.self_of_nhds (by positivity)
    (gammaFlux_lower hg hb hb' hu h hM)⟩

end Glass
