import Next.SpaceWave
import Mathlib.Analysis.Calculus.Deriv.Slope

open Real Set Filter
open scoped Topology
namespace Glass

private theorem lax_positive {f : ℝ → ℝ} {a : ℝ}
    (hf : HasDerivAt f a 0) (ha : 0 < a) (hz : f 0 = 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < f s := by
  filter_upwards [hf.tendsto_slope_zero_right.eventually (lt_mem_nhds ha),
    self_mem_nhdsWithin] with s h hs
  simp only [zero_add,hz,sub_zero,smul_eq_mul] at h
  exact pos_of_mul_pos_right h (inv_nonneg.mpr (show 0 < s from hs).le)

/-- For a weak compression of either acoustic family the unperturbed
Rankine-Hugoniot speed lies strictly within the middle half of the
characteristic gap, in absolute speed coordinates. -/
theorem lax_gap {γ : ℝ} (hg : 1 < γ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ q S s : ℝ, 0 < s → s ≤ s₀ →
      let pre := acousticC γ q S
      let shock := pre * chi γ s
      let post := acousticC γ (q+s) (S+jump γ s)
      pre < post ∧ 3*pre + post < 4*shock ∧ 4*shock < pre + 3*post := by
  let R := fun s => exp ((1-alpha γ)*s - jump γ s/(2*γ))
  have hR : HasDerivAt R (1-alpha γ) 0 := by
    have hd := (((hasDerivAt_id' (0:ℝ)).const_mul (1-alpha γ)).sub
      ((jump_deriv hg 0).div_const (2*γ))).exp
    simpa [R] using hd
  have hc : HasDerivAt (chi γ) ((1-alpha γ)/2) 0 := by
    have hd := (((Real.hasDerivAt_exp 0).const_mul (1-alpha γ)).const_add (alpha γ)).sqrt
      (by simp)
    simpa using! hd
  have h₁ := lax_positive ((hc.const_mul 4).sub (hR.const_add 3))
    (by linarith only [(alpha_bounds hg).2]) (by norm_num [R])
  have h₂ := lax_positive (((hR.const_mul 3).const_add 1).sub (hc.const_mul 4))
    (by linarith only [(alpha_bounds hg).2]) (by norm_num [R])
  obtain ⟨s₀,hs₀,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (h₁.and h₂)
  refine ⟨s₀,hs₀,?_⟩
  intro q S s hs hs' pre shock post
  have he : post = pre * R s := by
    unfold post pre acousticC cOut R
    rw [mul_assoc,← exp_add]
    congr 2
    ring
  obtain ⟨hl,hr⟩ := h (show s ∈ Ioc 0 s₀ from ⟨hs,hs'⟩)
  simp only [Pi.sub_apply] at hl hr
  have hp : 0 < pre := acousticC_pos hg _ _
  have hL := mul_pos hp hl
  have hU := mul_pos hp hr
  unfold shock
  rw [he]
  constructor
  · linarith only [hL,hU]
  constructor <;> linarith only [hL,hU]

end Glass
