import Paper.Sections.Inverse

open Real Set
namespace Glass

/-- Bounds on the pressure-to-sound ratio at the two opposite corners
of a unit box in log pressure and entropy. -/
theorem acoustic_box {γ : ℝ} (hg : 1 < γ) (q₀ S₀ : ℝ) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ q S : ℝ, |q-q₀| ≤ 1 → |S-S₀| ≤ 1 →
      exp q / acousticC γ q S ∈ Icc m M := by
  have hp := Real.sqrt_pos.mpr (zero_lt_one.trans hg)
  have hmono {x y u v : ℝ} (h : x ≤ y) (h' : u ≤ v) :
      gasH γ x u / √γ ≤ gasH γ y v / √γ :=
    div_le_div_of_nonneg_right (exp_le_exp.mpr (add_le_add
      (mul_le_mul_of_nonneg_left h (alpha_bounds hg).1.le)
      (mul_le_mul_of_nonneg_left h' (beta_pos hg).le))) hp.le
  refine ⟨gasH γ (q₀-1) (S₀-1) / √γ, gasH γ (q₀+1) (S₀+1) / √γ,
    div_pos (exp_pos _) hp, hmono (by linarith) (by linarith), ?_⟩
  intro q S hq hS
  rw [pressure_div_c hg]
  obtain ⟨hq₁,hq₂⟩ := abs_le.mp hq
  obtain ⟨hS₁,hS₂⟩ := abs_le.mp hS
  exact ⟨hmono (by linarith) (by linarith),hmono (by linarith) (by linarith)⟩

/-- The positive part of the strength has a linear entropy budget. -/
theorem jump_box {γ : ℝ} (hg : 1 < γ) :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℝ, |s| ≤ 1 → |jump γ (max s 0)| ≤ D*|s| := by
  refine ⟨1,one_pos,?_⟩
  intro s _
  have h₀ : 0 ≤ max s 0 := le_max_right _ _
  have hn : 0 ≤ jump γ (max s 0) := by
    simpa using (jump_strictMono hg).monotone h₀
  have hd (t : ℝ) : deriv (jump γ) t ≤ 1 := by
    rw [(jump_deriv hg t).deriv]
    exact sub_le_self _ (by positivity)
  have hu := image_sub_le_mul_sub_of_deriv_le
    (fun t => (jump_deriv hg t).differentiableAt) hd h₀
  rw [abs_of_nonneg hn,one_mul]
  simp only [jump_zero,sub_zero,one_mul] at hu
  exact hu.trans (max_le (le_abs_self _) (abs_nonneg _))

end Glass
