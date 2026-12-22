import Paper.Sections.VelocityGap
import Paper.Sections.RelativeFlux
import Paper.Sections.Inverse

/-! §8.1, (8.1). Local control of the signed acoustic velocity for both
families, with mass and transverse correction as independent arguments. -/
noncomputable section
open Set Metric Real
open scoped ContDiff Topology

namespace Glass

def acousticVelocity (γ σ : ℝ) (u : State) (m e : ℝ) :=
  σ * waveModulus γ σ u m e

theorem acousticVelocity_eq (γ σ : ℝ) (u : State) (m e : ℝ) :
    acousticVelocity γ σ u m e =
      σ * acousticC γ (log (pressure γ u)) (entropy γ u) * chi γ (σ*m) * exp (-e) := by
  simp only [acousticVelocity,waveModulus,mul_assoc]

variable {γ : ℝ} {p : State}

/-- One neighbourhood and one constant suffice, since replacing the mass
by the signed mass preserves the distance for either sign. -/
theorem acousticVelocity_local (hg : 1 < γ) (hp : Physical γ p) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ σ : ℝ, (σ = -1 ∨ σ = 1) →
      ∀ (u v : State) (m m' e e' : ℝ),
      ‖u-p‖ ≤ r → ‖v-p‖ ≤ r → |m| ≤ r → |m'| ≤ r → |e| ≤ r → |e'| ≤ r →
      |acousticVelocity γ σ u m e - acousticVelocity γ σ v m' e'| ≤
        K * (‖u-v‖ + |m-m'| + |e-e'|) := by
  have hphys : {u | Physical γ u} ∈ 𝓝 p := (physical_open hg).mem_nhds hp
  have hq := ((pressure_smooth γ).contDiffAt hphys).log hp.2.ne'
  have hs := (entropy_smooth hg).contDiffAt hphys
  let c := fun u => acousticC γ (log (pressure γ u)) (entropy γ u)
  have hc : ContDiffAt ℝ ∞ c p := by
    unfold c acousticC cOut
    exact contDiffAt_const.mul
      ((contDiffAt_const.mul (contDiffAt_const.add hq)).sub (hs.div_const _)).exp
  have hχ : ContDiff ℝ ∞ (chi γ) := by
    rw [← show (fun x => exp (log (chi γ x))) = chi γ from funext fun x => exp_log (chi_pos hg x)]
    exact (logChi_smooth hg).exp
  let F := fun z : State × ℝ × ℝ => c z.1 * chi γ z.2.1 * exp (-z.2.2)
  let b : State × ℝ × ℝ := (p,0,0)
  have h₁ : ContDiffAt ℝ ∞ (fun z : State × ℝ × ℝ => c z.1) b :=
    hc.comp (f := Prod.fst) b contDiffAt_fst
  have h₂ : ContDiffAt ℝ ∞ (fun z : State × ℝ × ℝ => chi γ z.2.1) b :=
    (hχ.comp (contDiff_fst.comp contDiff_snd)).contDiffAt
  have h₃ : ContDiffAt ℝ ∞ (fun z : State × ℝ × ℝ => exp (-z.2.2)) b := by fun_prop
  have hF : ContDiffAt ℝ 1 F b := ((h₁.mul h₂).mul h₃).of_le (by decide)
  obtain ⟨K,U,hU,hl⟩ := hF.exists_lipschitzOnWith
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hU
  refine ⟨r,(K:ℝ)+1,hr,by positivity,?_⟩
  intro σ hσ u v m m' e e' hu hv hm hm' he he'
  have hsign : |σ| = 1 := by rcases hσ with rfl|rfl <;> norm_num
  have hmem (z : State) (a d : ℝ) (hz : ‖z-p‖ ≤ r) (ha : |a| ≤ r) (hd : |d| ≤ r) :
      (z,σ*a,d) ∈ U := by
    apply hsub
    unfold b
    rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq,dist_eq_norm,Real.dist_eq,Real.dist_eq,
      sub_zero,sub_zero,abs_mul,hsign,one_mul]
    exact max_le hz (max_le ha hd)
  have hh := hl.dist_le_mul _ (hmem u m e hu hm he) _ (hmem v m' e' hv hm' he')
  rw [Real.dist_eq] at hh
  rw [acousticVelocity,acousticVelocity,← mul_sub,abs_mul,hsign,one_mul]
  refine hh.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) ?_ dist_nonneg (by positivity))
  rw [Prod.dist_eq,Prod.dist_eq,dist_eq_norm,Real.dist_eq,Real.dist_eq,
    ← mul_sub,abs_mul,hsign,one_mul]
  exact max_le (le_trans (le_add_of_nonneg_right (abs_nonneg _))
    (le_add_of_nonneg_right (abs_nonneg _)))
    (max_le (le_trans (le_add_of_nonneg_left (norm_nonneg _))
      (le_add_of_nonneg_right (abs_nonneg _))) (le_add_of_nonneg_left (by positivity)))

end Glass
