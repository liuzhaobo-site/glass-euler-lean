import Next.SpaceWave
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open Set
namespace Glass

/-- One Lipschitz constant controls all three spatial wave families on
the prescribed compact set of base states and the full strength interval. -/
theorem wave_magnitude {γ : ℝ} (hg : 1 < γ) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : Fin 3, ∀ p ∈ K, ∀ σ : ℝ, |σ| ≤ 1 →
      ‖spaceWave γ i σ p - p‖ ≤ C * |σ| := by
  let F := fun z : ℝ × (ℝ × ℝ × ℝ) => fun i : Fin 3 => spaceWave γ i z.1 z.2
  have hf : ContDiff ℝ 1 F :=
    contDiff_pi.mpr fun i => (spaceWave_smooth hg i).of_le (by decide)
  have hk : IsCompact (Icc (-1:ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨C,hC⟩ := hf.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  refine ⟨(C : ℝ)+1,by positivity,?_⟩
  intro i p hp σ hs
  have h := hC.dist_le_mul (σ,p) ⟨abs_le.mp hs,hp⟩ (0,p) ⟨by norm_num,hp⟩
  rw [dist_eq_norm, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero,
    max_eq_left (abs_nonneg _)] at h
  have hb := (norm_le_pi_norm (F (σ,p) - F (0,p)) i).trans h
  simp only [Pi.sub_apply, F, spaceWave_zero hg] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (lt_add_one _).le (abs_nonneg _))

end Glass
