import Next.SpaceWave
import Next.MixedWave

namespace Glass

/-- Exchange and signed merging errors for the spatial wave maps.
The same constants work for all families and all base states in the compact set. -/
theorem spaceWave_mixed {γ : ℝ} {K : Set (ℝ × ℝ × ℝ)} (hg : 1 < γ) (hK : IsCompact K) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ i j : Fin 3, ∀ p ∈ K, ∀ x y : ℝ, |x| ≤ r → |y| ≤ r →
      ‖spaceWave γ j y (spaceWave γ i x p) - spaceWave γ i x (spaceWave γ j y p)‖ ≤
        C * |x| * |y| ∧
      ‖spaceWave γ i y (spaceWave γ i x p) - spaceWave γ i (x+y) p‖ ≤ C * |x| * |y| := by
  -- Taking the sup norm over all family pairs and both defects gives one estimate.
  let F (z : (ℝ × ℝ) × (ℝ × ℝ × ℝ)) (i j : Fin 3) :=
    (spaceWave γ j z.1.2 (spaceWave γ i z.1.1 z.2) -
       spaceWave γ i z.1.1 (spaceWave γ j z.1.2 z.2),
     spaceWave γ i z.1.2 (spaceWave γ i z.1.1 z.2) -
       spaceWave γ i (z.1.1 + z.1.2) z.2)
  have hf : ContDiff ℝ 2 F := by
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    have hx : ContDiff ℝ 2 (fun z : (ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1.1) := by fun_prop
    have hy : ContDiff ℝ 2 (fun z : (ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1.2) := by fun_prop
    have hp : ContDiff ℝ 2 (fun z : (ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.2) := contDiff_snd
    have hi := (spaceWave_smooth hg i).comp (hx.prodMk hp)
    have hj := (spaceWave_smooth hg j).comp (hy.prodMk hp)
    exact (((spaceWave_smooth hg j).comp (hy.prodMk hi)).sub
      ((spaceWave_smooth hg i).comp (hx.prodMk hj))).prodMk
      (((spaceWave_smooth hg i).comp (hy.prodMk hi)).sub
        ((spaceWave_smooth hg i).comp ((hx.add hy).prodMk hp)))
  obtain ⟨r,C,hr,hC,h⟩ := mixed_wave_compact (F := F) hK (fun _ _ => hf.contDiffAt)
  refine ⟨r,C,hr,hC,?_⟩
  intro i j p hp x y hx hy
  have h₁ (a : ℝ) : F ((a,0),p) = 0 := by
    funext k l
    simp [F, spaceWave_zero hg]
  have h₂ (a : ℝ) : F ((0,a),p) = 0 := by
    funext k l
    simp [F, spaceWave_zero hg]
  have hb := h p hp x y hx hy
  rw [h₁, h₂, h₁, sub_zero, sub_zero, add_zero] at hb
  have hd := (norm_le_pi_norm (F ((x,y),p) i) j).trans
    ((norm_le_pi_norm (F ((x,y),p)) i).trans hb)
  rw [Prod.norm_def] at hd
  exact max_le_iff.mp hd

end Glass
