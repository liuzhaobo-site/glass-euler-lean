import Liu12
import PressureBV12
open Set Metric Real
noncomputable section
namespace Glass.New12

/-- Uniform local entropy-production bound on every admissible Rankine–Hugoniot
jump, including stationary contacts and identically equal states. -/
theorem jump_production_bound {γ : ℝ} (hg : 1 < γ) {p : State} (hp : Physical γ p) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
      ∀ u v : State, ‖u-p‖ ≤ ρ → ‖v-p‖ ≤ ρ → ∀ s : ℝ,
      s • (v-u) = flux γ v - flux γ u →
      0 ≤ -s*(entropy γ v-entropy γ u) →
      -s*(entropy γ v-entropy γ u) ≤ C*ρ^2*|log (pressure γ v)-log (pressure γ u)| := by
  obtain ⟨R,hR,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((physical_open hg).mem_nhds hp)
  let q : State → ℝ := fun u => log (pressure γ u)
  have hq : ContDiffOn ℝ 1 q {u | Physical γ u} :=
    ((pressure_smooth γ).log (fun _ h => h.2.ne')).of_le (by decide)
  obtain ⟨J,hJ⟩ := ((hq.locallyLipschitzOn (physical_convex hg)).mono hball).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall p R)
  have hf : ContDiffOn ℝ 1 (flux γ) {u | Physical γ u} := (flux_smooth γ).of_le (by decide)
  obtain ⟨K,hK⟩ := ((hf.locallyLipschitzOn (physical_convex hg)).mono hball).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall p R)
  let A : ℝ := (J:ℝ)+1
  let B : ℝ := (K:ℝ)+1
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hc := shockCoeff_pos hg
  let C := B*(2*shockCoeff γ/3)*(2*A)^2
  refine ⟨min R (1/(4*A)),C,by positivity,by unfold C; positivity,?_⟩
  intro ρ hρ hρr u v hu hv s he had
  by_cases hne : u = v
  · subst v; simp
  by_cases hs : s = 0
  · subst s; simp only [neg_zero,zero_mul]; positivity
  have huK : u ∈ closedBall p R := mem_closedBall.mpr (by rw [dist_eq_norm]; exact hu.trans (hρr.trans (min_le_left _ _)))
  have hvK : v ∈ closedBall p R := mem_closedBall.mpr (by rw [dist_eq_norm]; exact hv.trans (hρr.trans (min_le_left _ _)))
  let b := |q v-q u|
  have hb : b ≤ 2*A*ρ := by
    have hd : ‖v-u‖ ≤ 2*ρ := by
      have h := norm_sub_le_norm_sub_add_norm_sub v p u
      rw [norm_sub_rev p u] at h
      linarith
    have h := hJ.norm_sub_le hvK huK
    rw [Real.norm_eq_abs] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hd J.coe_nonneg).trans (by unfold A; nlinarith))
  have hbsmall : b ≤ 1/2 := by
    have hh := (le_div_iff₀ (show 0 < 4*A by positivity)).mp (hρr.trans (min_le_right _ _))
    exact hb.trans (by nlinarith only [hh])
  have hsB : |s| ≤ B := by
    have h := hK.norm_sub_le hvK huK
    rw [← he,norm_smul,Real.norm_eq_abs] at h
    have hn : 0 < ‖v-u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hne h.symm))
    have hh := le_of_mul_le_mul_right h hn
    exact hh.trans (by unfold B; linarith)
  obtain ⟨hbpos,_,hd⟩ := production_density hg (hball huK) (hball hvK) hne hs he had
  change 0 < b at hbpos
  have h0 := hd hbsmall
  change -s*(entropy γ v-entropy γ u)/b ≤ |s| *(2*shockCoeff γ/3)*b^2 at h0
  have h1 := (div_le_iff₀ hbpos).mp h0
  have hb2 : b^2 ≤ (2*A*ρ)^2 := pow_le_pow_left₀ hbpos.le hb 2
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_right hsB (by positivity : 0 ≤ 2*shockCoeff γ/3)) hb2 (sq_nonneg b) (by positivity : 0 ≤ B*(2*shockCoeff γ/3))
  exact h1.trans ((mul_le_mul_of_nonneg_right h2 hbpos.le).trans_eq (by unfold C; ring))
end Glass.New12
