import Next.AcousticDefect

open Real
namespace Glass

/-- One physical front with signed spatial strength σ. A contact has
zero acoustic increments, even if its own entropy strength is nonzero. -/
theorem acoustic_channels {γ : ℝ} (hg : 1 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : ℝ}, 0 ≤ V → V ≤ 1 →
    ∀ (p : ℝ × ℝ × ℝ) (i : Fin 3) (σ : ℝ),
      |p.1| ≤ V → |p.2.2 - entropy γ (reference γ)| ≤ V → |σ| ≤ V →
      let r := spaceWave γ i σ p
      let l := if i = 0 then σ else 0
      let d := if i = 2 then σ else 0
      |r.2.1-p.2.1+(r.1-p.1) - 2*d| ≤ C * V * (|l|+|d|) ∧
      |r.2.1-p.2.1-(r.1-p.1) - 2*l| ≤ C * V * (|l|+|d|) := by
  obtain ⟨C,hC,H⟩ := acoustic_defect hg
  refine ⟨C,hC,?_⟩
  intro V hv hv' p i σ hq hs hσ r l d
  by_cases hi : i = 1
  · subst i
    simp [r,l,d,spaceWave]
  have h := H hv hv' p i σ hq hs hσ (by omega)
  have he : r.1-p.1 = d-l := by
    fin_cases i <;> simp [r,spaceWave,d,l]
  have hld : l+d = σ ∧ |l|+|d| = |σ| := by
    fin_cases i <;> simp [l,d] at hi ⊢
  rw [he,hld.2,show r.2.1-p.2.1+(d-l)-2*d = r.2.1-p.2.1-σ by linarith only [hld.1],
    show r.2.1-p.2.1-(d-l)-2*l = r.2.1-p.2.1-σ by linarith only [hld.1]]
  exact ⟨h,h⟩

end Glass

