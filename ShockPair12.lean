import IdealMerge12
import Next.SpaceEntropy
open Real
noncomputable section
namespace Glass.Interaction12

/-- The sound-speed ratio across the actual spatial right-going shock. -/
theorem shock_sound_ratio {γ a : ℝ} (hg : 1 < γ) (ha : 0 ≤ a) (p : ℝ × ℝ × ℝ) :
    let r := spaceWave γ 2 (-a) p
    acousticC γ r.1 r.2.2 = acousticC γ p.1 p.2.2 * chi γ (-a)/chi γ a := by
  intro r
  have hγ : γ ≠ 0 := by linarith
  have hq : r.1 = p.1-a := by simp [r,spaceWave,sub_eq_add_neg]
  have hS : r.2.2 = p.2.2-jump γ a := by simp [r,spaceWave,max_eq_left ha]
  rw [hq,hS]
  unfold acousticC cOut
  rw [zero_add,zero_add]
  have he : (1-alpha γ)*(p.1-a)-(p.2.2-jump γ a)/(2*γ) =
      (1-alpha γ)*p.1-p.2.2/(2*γ)+log (chi γ (-a)/chi γ a) := by
    unfold jump alpha
    field_simp [hγ]
    ring
  rw [he,exp_add,exp_log (div_pos (chi_pos hg _) (chi_pos hg _))]
  ring

theorem right_shock_speed {γ a : ℝ} (hg : 1 < γ) (ha : 0 ≤ a) (p : ℝ × ℝ × ℝ) :
    rowShockSpeed γ 2 (-a) p = acousticC γ p.1 p.2.2*chi γ (-a) := by
  have h := shock_sound_ratio hg ha p
  simp only [rowShockSpeed,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,ite_false,neg_neg]
  rw [h,div_mul_cancel₀ _ (chi_pos hg a).ne']

theorem right_shock_pair {γ a b : ℝ} (hg : 1 < γ) (ha : 0 < a) (hb : 0 < b) (p : ℝ × ℝ × ℝ) :
    let s := rowShockSpeed γ 2 (-a) p
    let v := rowShockSpeed γ 2 (-b) (spaceWave γ 2 (-a) p)
    let u := rowShockSpeed γ 2 (-(a+b)) p
    v < u ∧ u < s := by
  intro s v u
  dsimp [s,v,u]
  rw [right_shock_speed hg ha.le,right_shock_speed hg hb.le,right_shock_speed hg (add_nonneg ha.le hb.le),shock_sound_ratio hg ha.le]
  have ⟨h₁,h₂⟩ := ideal_merge_order hg ha hb
  have hc := acousticC_pos hg p.1 p.2.2
  exact ⟨by simpa [mul_div_assoc,mul_assoc] using mul_lt_mul_of_pos_left h₁ hc,
    mul_lt_mul_of_pos_left h₂ hc⟩
end Glass.Interaction12
