import Paper.Sections.Inverse
import Paper.Sections.PrincipalDrift

/-! §6.2. The normalized reference state has unit acoustic speed.
The outgoing entropy for a shock of strength b includes the incoming entropy. -/

open Real Set
namespace Glass

variable {γ : ℝ}

theorem fixedStrength_reference (hg : 1 < γ) (b : ℝ) :
    fixedStrength hg b 0 (entropy γ (reference γ) + jump γ b) = b := by
  have hp : pressure γ (reference γ) = 1 :=
    pressure_conserved hg (w := triple γ 0 1) (one_pos.trans hg)
  have hs := acousticC_reference hg
  rw [hp,log_one] at hs
  exact ((incidentEntropy_iff hg b 0 (entropy γ (reference γ) + jump γ b) b
    (entropy γ (reference γ))).mp ⟨by rw [hs,one_mul],rfl⟩).1.symm

theorem strength_error (hg : 1 < γ) (b q S : ℝ) :
    |fixedStrength hg b q S - b| ≤
      (1-alpha γ) / beta γ * |q| + |S - (entropy γ (reference γ) + jump γ b)| := by
  have h := fixedStrength_lip hg b q S 0 (entropy γ (reference γ) + jump γ b)
  rw [fixedStrength_reference hg,sub_zero] at h
  have hp := beta_pos hg
  field_simp
  linarith only [h]

theorem strength_near (hg : 1 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {b q S : ℝ}, 0 < b → b ≤ 1/4 → |q| ≤ δ*b →
      |S - (entropy γ (reference γ) + jump γ b)| ≤ δ*b →
      1/2 ≤ exp q ∧ fixedStrength hg b q S ∈ Icc (b/2) (2*b) := by
  let K := (1-alpha γ) / beta γ
  have hK : 0 < K := div_pos (by linarith [(alpha_bounds hg).2]) (beta_pos hg)
  let δ := min 1 (1/2/(K+1))
  have hδ : (K+1)*δ ≤ 1/2 :=
    (le_div_iff₀' (by positivity : 0 < K+1)).mp (min_le_right _ _)
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro b q S hb hb' hq hs
  have hd : |fixedStrength hg b q S - b| ≤ b/2 := calc
    _ ≤ K * (δ*b) + δ*b := (strength_error hg b q S).trans
      (add_le_add (mul_le_mul_of_nonneg_left hq hK.le) hs)
    _ = (K+1)*δ*b := by ring
    _ ≤ (1/2)*b := mul_le_mul_of_nonneg_right hδ hb.le
    _ = b/2 := by ring
  have hq' := hq.trans (mul_le_of_le_one_left hb.le (show δ ≤ 1 from min_le_left _ _))
  obtain ⟨hl,hr⟩ := abs_le.mp hd
  exact ⟨by linarith [(abs_le.mp hq').1,Real.add_one_le_exp q],by linarith,by linarith⟩

end Glass
