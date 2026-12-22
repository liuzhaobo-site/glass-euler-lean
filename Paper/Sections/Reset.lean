import Paper.Sections.Simple

/-! State-space part of the equal-entropy reset of §2.2. -/
noncomputable section
open Real
namespace Glass
variable {γ ε : ℝ}

/-- Half the gap between the two Riemann invariants at fixed entropy. -/
def zGap (γ q S : ℝ) := gasH γ q S / (√γ * alpha γ)

theorem zGap_pos (hγ : 1 < γ) (q S : ℝ) : 0 < zGap γ q S :=
  div_pos (exp_pos _) (mul_pos (Real.sqrt_pos.2 (by linarith)) (alpha_bounds hγ).1)

theorem zInvariant_eq (hγ : 1 < γ) (ε q v S : ℝ) :
    zInvariant γ ε q v S = v + ε * zGap γ q S := by
  rw [zInvariant, mul_comm (alpha γ), ← div_div, pressure_div_c hγ, div_div]
  rfl

theorem zGap_surj (hγ : 1 < γ) (S : ℝ) {A : ℝ} (hA : 0 < A) :
    ∃ q, zGap γ q S = A := by
  have ha := (alpha_bounds hγ).1
  have hg : 0 < γ := by linarith
  refine ⟨(log (A*(√γ * alpha γ)) - beta γ*S) / alpha γ, ?_⟩
  rw [zGap, gasH, mul_div_cancel₀ _ ha.ne', sub_add_cancel,
    exp_log (by positivity), mul_div_cancel_right₀ _ (by positivity)]

theorem zGap_strictMono (hγ : 1 < γ) (S : ℝ) :
    StrictMono (fun q => zGap γ q S) := by
  have ha := (alpha_bounds hγ).1
  have hg : 0 < γ := by linarith
  intro q r h
  exact div_lt_div_of_pos_right
    (exp_lt_exp.mpr (add_lt_add_left (mul_lt_mul_of_pos_left h ha) _)) (by positivity)

theorem simpleV_eq_gap (γ ε q v S σ : ℝ) :
    simpleV γ ε q v S σ = v + ε * (zGap γ (simpleQ ε q σ) S - zGap γ q S) := by
  rw [simpleV, sub_div]
  rfl

theorem simple_endpoint (hε : ε^2 = 1) (q r : ℝ) :
    simpleQ ε q (ε * (r-q)) = r := by
  unfold simpleQ
  rw [← mul_assoc, ← pow_two, hε, one_mul, add_sub_cancel]

private theorem two_step_algebra {A B M u v : ℝ} (hε : ε^2 = 1)
    (hM : M = (A+B+ε*(v-u))/2) :
    u + ε*(M-A) + (-ε)*(B-M) = v ∧
    |M-A| + |B-M| ≤ |B-A| + |v-u| := by
  constructor
  · rw [hM]
    linear_combination (v-u)*hε
  · have hab : |ε| = 1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
      (by rw [sq_abs, hε, one_pow])
    have h1 := abs_add_le (B-A) (ε*(v-u))
    have h2 := abs_sub (B-A) (ε*(v-u))
    rw [abs_mul, hab, one_mul] at h1 h2
    have he₁ : B-A+ε*(v-u) = 2*(M-A) := by linarith
    have he₂ : B-A-ε*(v-u) = 2*(B-M) := by linarith
    rw [he₁, abs_mul, abs_of_pos (by norm_num : (0 : ℝ)<2)] at h1
    rw [he₂, abs_mul, abs_of_pos (by norm_num : (0 : ℝ)<2)] at h2
    linarith

/-- Any two fixed-entropy states have a two-wave connection. The order of the families
is chosen to keep the intermediate pressure positive; no smallness is required.
The last inequality controls the total variation in the half-gap coordinate. -/
theorem equal_entropy_reset (hγ : 1 < γ) (q₀ v₀ q₁ v₁ S : ℝ) :
    ∃ ε q v σ₀ σ₁ : ℝ, ε^2 = 1 ∧
      simpleQ ε q₀ σ₀ = q ∧ simpleV γ ε q₀ v₀ S σ₀ = v ∧
      simpleQ (-ε) q σ₁ = q₁ ∧ simpleV γ (-ε) q v S σ₁ = v₁ ∧
      zInvariant γ (-ε) q v S = zInvariant γ (-ε) q₀ v₀ S ∧
      zInvariant γ ε q₁ v₁ S = zInvariant γ ε q v S ∧
      |zGap γ q S - zGap γ q₀ S| + |zGap γ q₁ S - zGap γ q S| ≤
        |zGap γ q₁ S - zGap γ q₀ S| + |v₁-v₀| := by
  obtain ⟨ε,hε,hv⟩ : ∃ ε : ℝ, ε^2=1 ∧ 0 ≤ ε*(v₁-v₀) := by
    rcases le_total v₀ v₁ with hl | hl
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  obtain ⟨q,hq⟩ := zGap_surj hγ S (div_pos
    (add_pos_of_pos_of_nonneg (add_pos (zGap_pos hγ q₀ S) (zGap_pos hγ q₁ S)) hv)
    (show (0 : ℝ)<2 by norm_num))
  let σ₀ := ε*(q-q₀)
  let σ₁ := (-ε)*(q₁-q)
  let v := simpleV γ ε q₀ v₀ S σ₀
  have hq₀ : simpleQ ε q₀ σ₀ = q := simple_endpoint hε q₀ q
  have hq₁ : simpleQ (-ε) q σ₁ = q₁ := simple_endpoint (by rw [neg_sq,hε]) q q₁
  obtain ⟨hvel,htv⟩ := two_step_algebra hε hq
  have hv₁ : simpleV γ (-ε) q v S σ₁ = v₁ := by
    unfold v
    rw [simpleV_eq_gap, simpleV_eq_gap, hq₀, hq₁]
    exact hvel
  refine ⟨ε,q,v,σ₀,σ₁,hε,hq₀,rfl,hq₁,hv₁,?_,?_,htv⟩
  · simpa only [hq₀] using simple_invariant hγ ε q₀ v₀ S σ₀
  · simpa only [hq₁,hv₁,neg_neg] using simple_invariant hγ (-ε) q v S σ₁

end Glass

