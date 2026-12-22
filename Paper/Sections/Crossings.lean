import Paper.Basic.Shock
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Order.IntermediateValue

/-! §2.2. Exact splitting of an entropy increase into shock increments. -/

namespace Glass

/-- Take full shocks first and reduce the last strength if necessary.
When `H = 0` there is no shock. When `b = 0` omit the last shock.
The estimate counts one extra slot even if the remainder vanishes. -/
theorem shock_crossings {γ : ℝ} (hγ : 1 < γ) :
    ∃ K : ℝ, 0 < K ∧ ∀ ρ H : ℝ, 0 < ρ → ρ ≤ 1 / 2 → 0 ≤ H →
      ∃ n : ℕ, ∃ b : ℝ, 0 ≤ b ∧ b ≤ ρ ∧
        H = n * jump γ ρ + jump γ b ∧
        (n : ℝ) + 1 ≤ K * (1 + H / ρ ^ 3) ∧
        (H = 0 ↔ n = 0 ∧ b = 0) ∧
        (∀ i : ℕ, i ≤ n → ∀ S : ℝ, S + i * jump γ ρ ∈ Set.Icc S (S + H)) ∧
        n = ⌊H / jump γ ρ⌋₊ ∧ b < ρ := by
  let c := shockCoeff γ / 12
  have hc : 0 < c := div_pos (shockCoeff_pos hγ) (by norm_num)
  refine ⟨1 + c⁻¹, by positivity, ?_⟩
  intro ρ H hr hr' hH
  have hd := jump_pos hγ hr
  have hlow : c * ρ ^ 3 ≤ jump γ ρ := (jump_bounds hγ hr hr').1
  let n := ⌊H / jump γ ρ⌋₊
  have hn : (n : ℝ) ≤ H / jump γ ρ := Nat.floor_le (div_nonneg hH hd.le)
  have hn' : (n : ℝ) * jump γ ρ ≤ H := (le_div_iff₀ hd).mp hn
  have hu : H < (n + 1 : ℝ) * jump γ ρ :=
    (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have hrem : H - n * jump γ ρ < jump γ ρ := by linarith only [hu]
  have hrem' : H - n * jump γ ρ ∈ Set.Icc (jump γ 0) (jump γ ρ) :=
    ⟨by rw [jump_zero]; exact sub_nonneg.mpr hn', hrem.le⟩
  have hj : ContinuousOn (jump γ) (Set.Icc 0 ρ) :=
    fun x _ => (jump_deriv hγ x).continuousAt.continuousWithinAt
  obtain ⟨b, hb, he⟩ := intermediate_value_Icc hr.le hj hrem'
  have heq : H = n * jump γ ρ + jump γ b := by linarith only [he]
  refine ⟨n, b, hb.1, hb.2, heq, ?_, ?_, ?_, rfl,
    (jump_strictMono hγ).lt_iff_lt.mp (he.trans_lt hrem)⟩
  · calc
      (n : ℝ) + 1 ≤ H / (c * ρ ^ 3) + 1 := add_le_add
        (hn.trans (div_le_div_of_nonneg_left hH (by positivity) hlow)) le_rfl
      _ = c⁻¹ * (H / ρ ^ 3) + 1 := by field_simp
      _ ≤ c⁻¹ * (H / ρ ^ 3) + 1 + (c⁻¹ + H / ρ ^ 3) :=
        le_add_of_nonneg_right (by positivity)
      _ = (1 + c⁻¹) * (1 + H / ρ ^ 3) := by ring
  · constructor
    · intro h0
      have hn0 : n = 0 := by simp [n, h0]
      refine ⟨hn0, (jump_strictMono hγ).injective ?_⟩
      simpa [h0, hn0] using he
    · rintro ⟨hn0, hb0⟩
      simpa [hn0, hb0] using heq
  · intro i hi S
    exact ⟨le_add_of_nonneg_right (by positivity),
      add_le_add le_rfl ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hd.le).trans hn')⟩

end Glass
