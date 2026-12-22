import Next.WaveJacobian
import Next.SpaceMixed

namespace Glass

/-- A single signed strength, in the spatial ordering of the fan. -/
noncomputable def waveSlot (i : Fin 3) (x : ℝ) : ℝ × ℝ × ℝ :=
  if i = 0 then (x,0,0) else if i = 1 then (0,x,0) else (0,0,x)

theorem waveSlot_norm (i : Fin 3) (x : ℝ) : ‖waveSlot i x‖ = |x| := by
  fin_cases i <;> simp [waveSlot,Prod.norm_def,Real.norm_eq_abs,abs_nonneg]

/-- In spatial order the predicted endpoint is exact. An inverted pair uses
the exchange bound and an equal-family pair uses the signed merging bound. -/
theorem predict_fan {γ : ℝ} {K : Set (ℝ × ℝ × ℝ)} (hg : 1 < γ) (hK : IsCompact K) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ i j : Fin 3, ∀ p ∈ K, ∀ x y : ℝ, |x| ≤ r → |y| ≤ r →
        ‖spaceWave γ j y (spaceWave γ i x p) - fanEnd γ p (waveSlot i x + waveSlot j y)‖ ≤
          C * |x| * |y| := by
  obtain ⟨r,C,hr,hC,h⟩ := spaceWave_mixed hg hK
  refine ⟨r,C,hr,hC,?_⟩
  intro i j p hp x y hx hy
  obtain ⟨hexchange,hmerge⟩ := h i j p hp x y hx hy
  have hn : 0 ≤ C * |x| * |y| := by positivity
  fin_cases i <;> fin_cases j <;> simp [waveSlot,fanEnd,spaceWave_zero hg] <;>
    first | exact hmerge | exact hexchange | exact hn

end Glass
