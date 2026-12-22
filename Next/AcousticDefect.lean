import Next.PredictFan
import Paper.Sections.PrincipalDrift

/-! §4.2. The acoustic velocity increment differs from the signed
strength by a product of the strength and the size of the data. -/
open Real Metric
namespace Glass

theorem acoustic_defect {γ : ℝ} (hg : 1 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : ℝ}, 0 ≤ V → V ≤ 1 →
      ∀ (p : ℝ × ℝ × ℝ) (i : Fin 3) (σ : ℝ),
      |p.1| ≤ V → |p.2.2 - entropy γ (reference γ)| ≤ V → |σ| ≤ V → (i = 0 ∨ i = 2) →
      let r := spaceWave γ i σ p
      |r.2.1-p.2.1-σ| ≤ C * V * |σ| := by
  let p₀ : ℝ × ℝ × ℝ := (0,0,entropy γ (reference γ))
  let z₀ := (p₀,(0 : ℝ × ℝ × ℝ))
  let F := Function.uncurry (fanEnd γ)
  have hf : ContDiff ℝ 2 F := fanEnd_smooth hg
  have hd : ContDiff ℝ 1 (fderiv ℝ F) := hf.fderiv_right (by decide)
  obtain ⟨K,hK⟩ := hd.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall z₀ 1) (isCompact_closedBall _ _)
  refine ⟨(K:ℝ)+1,by positivity,?_⟩
  intro V hV hV' p i σ hq hS hσ hi
  -- Translating the initial velocity to zero leaves the increment unchanged.
  let b : ℝ × ℝ × ℝ := (p.1,0,p.2.2)
  let a := waveSlot i σ
  have h₀ : dist b p₀ ≤ V := by
    simp only [b,p₀,Prod.dist_eq,dist_self,Real.dist_eq,sub_zero]
    exact max_le hq (max_le hV hS)
  have hx : (b,(0 : ℝ × ℝ × ℝ)) ∈ closedBall z₀ V := by
    rw [mem_closedBall,Prod.dist_eq,dist_self]
    exact max_le h₀ hV
  have hy : (b,a) ∈ closedBall z₀ V := by
    rw [mem_closedBall,Prod.dist_eq,dist_zero_right,waveSlot_norm]
    exact max_le h₀ hσ
  have bound (z) (hz : z ∈ closedBall z₀ V) :
      ‖fderiv ℝ F z - fderiv ℝ F z₀‖ ≤ ((K:ℝ)+1) * V := by
    have ht := hK.dist_le_mul z (closedBall_subset_closedBall hV' hz)
      z₀ (mem_closedBall_self zero_le_one)
    rw [dist_eq_norm_sub] at ht
    exact ht.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (mem_closedBall.mp hz) dist_nonneg (by positivity))
  have h := (convex_closedBall z₀ V).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hf.differentiable (by decide) z) bound hx hy
  have Δ : (b,a) - (b,(0 : ℝ × ℝ × ℝ)) = (0,a) := by
    exact Prod.ext (sub_self b) (sub_zero a)
  have hnorm : ‖((0 : ℝ × ℝ × ℝ),a)‖ = |σ| := by
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),waveSlot_norm]
  have hD : fderiv ℝ F z₀ (0,a) = fderiv ℝ (fanEnd γ p₀) 0 a := by
    have hJ := (hasFDerivAt_const (𝕜 := ℝ) p₀ (0 : ℝ × ℝ × ℝ)).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ × ℝ × ℝ))
    have hc := (hf.differentiable (by decide) z₀).hasFDerivAt.comp (0 : ℝ × ℝ × ℝ) hJ
    rw [show fderiv ℝ (fanEnd γ p₀) 0 = _ from hc.fderiv]
    rfl
  have hA : (fderiv ℝ (fanEnd γ p₀) 0 a).2.1 = σ := by
    have hp : pressure γ (reference γ) = 1 :=
      pressure_conserved hg (w := triple γ 0 1) (one_pos.trans hg)
    have hr := acousticC_reference hg
    rw [hp,log_one] at hr
    rw [fanEnd_deriv hg]
    rcases hi with rfl|rfl <;> simp [p₀,a,waveSlot,hr]
  rw [Δ,hnorm,hD] at h
  have hv := (norm_fst_le _).trans ((norm_snd_le _).trans h)
  change ‖(fanEnd γ b a).2.1 - (fanEnd γ b 0).2.1 -
    (fderiv ℝ (fanEnd γ p₀) 0 a).2.1‖ ≤ _ at hv
  have hw : fanEnd γ b a = spaceWave γ i σ b := by
    fin_cases i <;> simp [a,waveSlot,fanEnd,spaceWave_zero hg]
  rw [Real.norm_eq_abs,hw,fanEnd_zero hg,hA] at hv
  have he : (spaceWave γ i σ p).2.1 - p.2.1 = (spaceWave γ i σ b).2.1 - b.2.1 := by
    rcases hi with rfl|rfl <;> simp [spaceWave,b]
  dsimp only
  rw [he]
  exact hv

end Glass
