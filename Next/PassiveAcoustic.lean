import Next.AcousticEssential
import Next.AcousticIntegrable
import Next.UniformAcoustic

open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Glass

/-- Both acoustic estimates on the physical unit interval. A finite slice
may have a different number of waves at every accuracy and time. -/
theorem passive_acoustic {γ : ℝ} (hg : 1 < γ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {A V : ℝ}, 0 ≤ A → 0 ≤ V → V ≤ 1 →
    ∀ (m : ℝ → ℕ → ℕ) (x : ∀ t n, Fin (m t n) → ℝ)
      (f : ∀ t n, Fin (m t n) → SliceFront) (fresh : ∀ n, Fin (m 4 n) → ℝ)
      (U : Path) (p : State),
    let u := fun t y => p2 γ (U t y) - p2 γ p
    (∀ t ∈ Icc (0:ℝ) 8, ∀ n,
      (∀ i, (f t n i).Small γ V) ∧
      (∑ i, (((f t n i).deltaState γ).2.1 - ((f t n i).deltaState γ).1)) = 0 ∧
      (∑ i, (|(f t n i).left|+|(f t n i).right|)) ≤ A ∧
      (∑ i, (f t n i).extra) ≤ A*V) →
    (∀ n, (∀ i, 0 ≤ fresh n i) ∧ (∑ i, fresh n i) ≤ A*V ∧
      (∀ i, fresh n i < |(f 4 n i).left| → DirectFlight (-1) 1 (x 4 n i) false) ∧
      (∀ i, fresh n i < |(f 4 n i).right| → DirectFlight (-1) 1 (x 4 n i) true)) →
    (∀ t ∈ Icc (0:ℝ) 8, Integrable (u t) (dx 1) ∧
      Tendsto (fun n => ∫ y, ‖acousticSlice γ (x t n) (f t n) y - u t y‖ ∂dx 1)
        atTop (𝓝 0)) →
    (∀ t ∈ Icc (0:ℝ) 8, eLpNorm (u t) ∞ (dx 1) + tv2 1 (u t) ≤ ENNReal.ofReal (D*A)) ∧
      eLpNorm (u 4) ∞ (dx 1) + tv2 1 (u 4) ≤ ENNReal.ofReal (D*A*V) := by
  obtain ⟨C,hC,H⟩ := uniform_acoustic hg
  obtain ⟨B,hB,J⟩ := passive_slice hg
  refine ⟨max C B,hC.trans_le (le_max_left _ _),?_⟩
  intro A V ha hv hv' m x f fresh U p u hs hf ht
  constructor
  · intro t h
    refine acoustic_essential (F := fun n => acousticSlice γ (x t n) (f t n))
      ?_ (fun n => acoustic_integrable γ _ _) (ht t h).1 (ht t h).2
    intro n
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hs t h n
    exact (H (x t n) (f t n) ha hv hv' h₁ h₂ h₃
      (h₄.trans (mul_le_of_le_one_right ha hv'))).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) ha))
  · have h : (4:ℝ) ∈ Icc (0:ℝ) 8 := by norm_num
    refine acoustic_essential (F := fun n => acousticSlice γ (x 4 n) (f 4 n))
      ?_ (fun n => acoustic_integrable γ _ _) (ht 4 h).1 (ht 4 h).2
    intro n
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hs 4 h n
    obtain ⟨k₁,k₂,k₃,k₄⟩ := hf n
    have hh := J (x 4 n) (f 4 n) (fresh n) (a := -1) (b := 1)
      (by norm_num) ha hv hv' h₁ h₂ h₃ h₄ k₁ k₂ k₃ k₄
    have sub : Icc (0:ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc (by norm_num) le_rfl
    refine le_trans ?_ (hh.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) ha) hv)))
    exact add_le_add (iSup_le fun y => iSup_le fun hy => le_iSup₂_of_le y (sub hy) le_rfl)
      (eVariationOn.mono _ sub)

end Glass

