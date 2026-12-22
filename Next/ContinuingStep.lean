import Next.InteractionBirth

namespace Glass

/-- Signed strength in spatial family order: left, contact, right. -/
noncomputable def waveComponent (i : Fin 3) (a : ℝ × ℝ × ℝ) : ℝ :=
  if i = 0 then a.1 else if i = 1 then a.2.1 else a.2.2

theorem waveComponent_slot (i j : Fin 3) (x : ℝ) :
    waveComponent i (waveSlot j x) = if i = j then x else 0 := by
  fin_cases i <;> fin_cases j <;> simp [waveComponent,waveSlot]

theorem waveComponent_add (i : Fin 3) (a b : ℝ × ℝ × ℝ) :
    waveComponent i (a+b) = waveComponent i a + waveComponent i b := by
  fin_cases i <;> rfl

theorem waveComponent_error (i : Fin 3) (a b : ℝ × ℝ × ℝ) :
    |waveComponent i a - waveComponent i b| ≤ ‖a-b‖ := by
  rw [← Real.norm_eq_abs]
  fin_cases i
  · exact norm_fst_le (a-b)
  · exact (norm_fst_le (a-b).2).trans (norm_snd_le (a-b))
  · exact (norm_snd_le (a-b).2).trans (norm_snd_le (a-b))

/-- A positive left input can only meet a nonpositive wave of its own
family. The positive output obeys the multiplicative estimate even when
the incident step cancels completely. -/
theorem continuing_step (i j : Fin 3) {x y C : ℝ} {a : ℝ × ℝ × ℝ}
    (hx : 0 < x) (hy : i = j → y ≤ 0) (hc : 0 ≤ C)
    (ha : ‖a - (waveSlot i x + waveSlot j y)‖ ≤ C * |x| * |y|) :
    max (waveComponent i a) 0 ≤ x * (1+C * |y|) := by
  have h := (abs_le.mp ((waveComponent_error i a _).trans ha)).2
  rw [waveComponent_add, waveComponent_slot, waveComponent_slot, ite_eq_left rfl,
    abs_of_pos hx] at h
  have hle : (if i = j then y else 0) ≤ 0 := by
    split
    · exact hy ‹i = j›
    · exact le_rfl
  exact max_le (by linarith only [h,hle]) (by positivity)

/-- The same estimate with the continuing step on the right. -/
theorem continuing_step_right (i j : Fin 3) {x y C : ℝ} {a : ℝ × ℝ × ℝ}
    (hy : 0 < y) (hx : i = j → x ≤ 0) (hc : 0 ≤ C)
    (ha : ‖a - (waveSlot i x + waveSlot j y)‖ ≤ C * |x| * |y|) :
    max (waveComponent j a) 0 ≤ y * (1+C * |x|) := by
  apply continuing_step j i hy (fun he => hx he.symm) hc
  rw [add_comm (waveSlot j y), mul_right_comm C]
  exact ha

end Glass
