import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! §2.2. Quantitative parameter selection for exact termination. -/

namespace Glass

private lemma cubert_cube {x : ℝ} (hx : 0 < x) :
    (x ^ (3 : ℝ)⁻¹) ^ 3 = x := by
  simpa using Real.rpow_inv_natCast_pow hx.le (show (3 : ℕ) ≠ 0 by decide)

/-- Both the estimate printed in §2.2 and a version useful for absorbing
the constants in the budget. Here `a` is the cube root of `1/c₀`. -/
theorem selection_paper {c₀ ρ δ : ℝ} (hc : 0 < c₀) (hr : 0 < ρ) (hd : 0 < δ) :
    let j := ⌈δ / ρ ^ 3⌉₊
    let b := (δ / (c₀ * j)) ^ (3 : ℝ)⁻¹
    let a := (c₀⁻¹) ^ (3 : ℝ)⁻¹
    1 ≤ j ∧ 0 < b ∧ δ = c₀ * j * b ^ 3 ∧ b ≤ a * ρ ∧
    j * b ^ 2 ≤ a ^ 2 * ((δ ^ (3 : ℝ)⁻¹) ^ 2 + δ / ρ) ∧
    j * b ^ 2 ≤ a ^ 2 * (ρ ^ 2 + δ / ρ) ∧
    (j : ℝ) ≤ 1 + δ / ρ ^ 3 := by
  intro j b a
  have hj : 0 < j := Nat.ceil_pos.mpr (by positivity)
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j from hj)
  have hj₀ : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hj₁ : δ ≤ (j : ℝ) * ρ ^ 3 :=
    (div_le_iff₀ (by positivity : 0 < ρ ^ 3)).mp (Nat.le_ceil _)
  have hj₂ : (j : ℝ) ≤ 1 + δ / ρ ^ 3 := by
    rw [add_comm]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hb : 0 < b := Real.rpow_pos_of_pos (by positivity) _
  have ha : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have hb₃ : b ^ 3 = δ / (c₀ * j) := cubert_cube (by positivity)
  have ha₃ : a ^ 3 = c₀⁻¹ := cubert_cube (by positivity)
  have bound (x : ℝ) (hx : 0 < x) (h : δ ≤ j * x ^ 3) : b ≤ a * x := by
    apply (pow_le_pow_iff_left₀ hb.le (by positivity : 0 ≤ a * x)
      (show (3 : ℕ) ≠ 0 by decide)).mp
    rw [hb₃, mul_pow, ha₃, div_le_iff₀ (by positivity)]
    calc
      δ ≤ j * x ^ 3 := h
      _ = c₀⁻¹ * x ^ 3 * (c₀ * j) := by field_simp
  have hbr := bound ρ hr hj₁
  have hbd := bound (δ ^ (3 : ℝ)⁻¹) (Real.rpow_pos_of_pos hd _) (by
    rw [cubert_cube hd]
    exact le_mul_of_one_le_left hd.le hj')
  have estimate (x : ℝ) (hx : b ≤ a * x) :
      j * b ^ 2 ≤ a ^ 2 * (x ^ 2 + δ / ρ) := by
    calc
      j * b ^ 2 ≤ (1 + δ / ρ ^ 3) * b ^ 2 := by gcongr
      _ = b ^ 2 + δ / ρ ^ 3 * b ^ 2 := by ring
      _ ≤ (a * x) ^ 2 + δ / ρ ^ 3 * (a * ρ) ^ 2 := by gcongr
      _ = a ^ 2 * (x ^ 2 + δ / ρ) := by field_simp
  refine ⟨hj, hb, ?_, hbr, estimate _ hbd, estimate _ hbr, hj₂⟩
  rw [hb₃, mul_div_cancel₀ _ (by positivity)]

/-- Absorb the budget constant before calling Proposition 2.3. The three
constants are independent of the datum, the interval length and the radii. -/
theorem selection {c₀ C : ℝ} (hc : 0 < c₀) (hC : 0 < C) (b₀ : ℝ) (hb : 0 < b₀) :
    ∃ c ρ₀ K : ℝ, 0 < c ∧ 0 < ρ₀ ∧ 0 < K ∧ ∀ ρ δ : ℝ,
      0 < ρ → ρ ≤ ρ₀ → 0 < δ → δ ≤ c * ρ →
      ∃ j : ℕ, ∃ b : ℝ, 1 ≤ j ∧ 0 < b ∧ b ≤ b₀ ∧ j * b ^ 2 ≤ c₀ ∧
        δ = c₀ * j * b ^ 3 ∧ C * b ≤ ρ ∧ C * j ≤ K * (1 + δ / ρ ^ 3) := by
  let a := (c₀⁻¹) ^ (3 : ℝ)⁻¹
  let D := C * a
  let u := c₀ / (2 * a ^ 2)
  have ha : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have hD : 0 < D := mul_pos hC ha
  have hu : 0 < u := by unfold u; positivity
  refine ⟨u / D, min 1 (min u (b₀ / a)) * D, C * (1 + D ^ 3),
    by positivity, by positivity, by positivity, ?_⟩
  intro ρ δ hr hr' hd hd'
  let r := ρ / D
  have h : 0 < r := div_pos hr hD
  have h₁ : r ≤ min 1 (min u (b₀ / a)) := (div_le_iff₀ hD).mpr hr'
  obtain ⟨h₂, h₃⟩ := le_min_iff.mp h₁
  obtain ⟨h₄, h₅⟩ := le_min_iff.mp h₃
  have hδ : δ / r ≤ u := by
    apply (div_le_iff₀ h).mpr
    exact hd'.trans_eq (by unfold r; ring)
  let j := ⌈δ / r ^ 3⌉₊
  let b := (δ / (c₀ * j)) ^ (3 : ℝ)⁻¹
  obtain ⟨hj, hb', he, hbr, _, hjb, ht⟩ := selection_paper hc h hd
  refine ⟨j, b, hj, hb', hbr.trans ?_, hjb.trans ?_, he, ?_, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ ha).mp h₅
  · calc
      a ^ 2 * (r ^ 2 + δ / r) ≤ a ^ 2 * (u + u) :=
        mul_le_mul_of_nonneg_left (add_le_add ((sq_le h.le h₂).trans h₄) hδ) (sq_nonneg a)
      _ = c₀ := by unfold u; field_simp; ring
  · calc
      C * b ≤ C * (a * r) := mul_le_mul_of_nonneg_left hbr hC.le
      _ = ρ := by rw [← mul_assoc]; exact mul_div_cancel₀ _ hD.ne'
  · calc
      C * j ≤ C * (1 + δ / r ^ 3) := mul_le_mul_of_nonneg_left ht hC.le
      _ = C * (1 + D ^ 3 * (δ / ρ ^ 3)) := by unfold r; field_simp
      _ ≤ C * (1 + D ^ 3) * (1 + δ / ρ ^ 3) := by
        rw [show C * (1 + D ^ 3) * (1 + δ / ρ ^ 3) =
          C * (1 + D ^ 3 * (δ / ρ ^ 3)) + C * (D ^ 3 + δ / ρ ^ 3) by ring]
        exact le_add_of_nonneg_right (by positivity)

/-- Entropy error after the free transfer, and the remaining increment to
a prescribed entropy. The threshold `C/c₀` is uniform in both radii. -/
theorem entropy_remainder {c₀ C δ b Sp Sf Sq : ℝ} {j : ℕ}
    (hc : 0 < c₀) (he : δ = c₀ * j * b ^ 3)
    (hf : |Sf - Sp| ≤ C * j * b ^ 3) (hq : C / c₀ * δ ≤ Sq - Sp) :
    |Sf - Sp| ≤ C / c₀ * δ ∧ 0 ≤ Sq - Sf ∧ Sq - Sf ≤ 2 * (Sq - Sp) := by
  have h : |Sf - Sp| ≤ C / c₀ * δ := hf.trans_eq (by rw [he]; field_simp)
  obtain ⟨hm, hp⟩ := abs_le.mp (h.trans hq)
  exact ⟨h, by linarith only [hp], by linarith only [hm]⟩

open Filter Asymptotics Topology

/-- The bounded-time criterion in §2.2, conditional on both estimates
of (2.3) along the chosen radius function in the stated range. -/
theorem bounded_time_iff {T δ : ℝ → ℝ} {a A L : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hL : 0 < L)
    (h : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < δ ρ ∧
      a * L * (1 + δ ρ / ρ ^ 3) ≤ T ρ ∧ T ρ ≤ A * L * (1 + δ ρ / ρ ^ 3)) :
    (∃ M : ℝ, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), T ρ ≤ M) ↔
      δ =O[𝓝[>] (0 : ℝ)] (fun ρ => ρ ^ 3) := by
  have hr : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ := self_mem_nhdsWithin
  rw [isBigO_iff]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M / (a * L), ?_⟩
    filter_upwards [hr, h, hM] with ρ hρ ⟨hd, hlo, _⟩ hm
    rw [Real.norm_of_nonneg hd.le, Real.norm_of_nonneg (pow_nonneg hρ.le _)]
    apply (div_le_iff₀ (pow_pos hρ 3)).mp
    apply (le_div_iff₀' (mul_pos ha hL)).mpr
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (mul_pos ha hL).le).trans (hlo.trans hm)
  · rintro ⟨B, hB⟩
    refine ⟨A * L * (1 + B), ?_⟩
    filter_upwards [hr, h, hB] with ρ hρ ⟨hd, _, hhi⟩ hb'
    rw [Real.norm_of_nonneg hd.le, Real.norm_of_nonneg (pow_nonneg hρ.le _)] at hb'
    exact hhi.trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl 1) ((div_le_iff₀ (pow_pos hρ 3)).mpr hb')) (mul_pos hA hL).le)

end Glass
