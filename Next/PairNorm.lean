import Next.DataNorm
import Next.EuclidMeans

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Glass

def p2 (γ : ℝ) (u : State) : EuclideanSpace ℝ (Fin 2) :=
  acousticPair (Real.log (pressure γ u),u 1)

def tv2 (L : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  ⨅ g : {g : ℝ → EuclideanSpace ℝ (Fin 2) // f =ᵐ[dx L] g},
    eVariationOn g.val (Ioo 0 L)

private def padPair (u : EuclideanSpace ℝ (Fin 2)) : State := triple (u 0) (u 1) 0
private def readPair (u : State) : EuclideanSpace ℝ (Fin 2) := acousticPair (u 0,u 1)

private theorem padPair_dist (u v : EuclideanSpace ℝ (Fin 2)) :
    dist (padPair u) (padPair v) = dist u v := by
  rw [dist_eq_norm,dist_eq_norm,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (u 0-v 0)^2+((u 1-v 1)^2+(((0:ℝ)-0)^2+0)) = _
  simp

private theorem readPair_lip : LipschitzWith 1 readPair := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (u 0-v 0)^2+((u 1-v 1)^2+0) ≤ (u 0-v 0)^2+((u 1-v 1)^2+((u 2-v 2)^2+0))
  linarith only [sq_nonneg (u 2-v 2)]

private theorem padPair_lip : LipschitzWith 1 padPair := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one,one_mul,padPair_dist]

private theorem pair_sup (w : ℝ → EuclideanSpace ℝ (Fin 2)) :
    eLpNorm w ∞ (dx 1) = eLpNorm (padPair ∘ w) ∞ (dx 1) := by
  by_cases hw : AEStronglyMeasurable w (dx 1)
  · refine eLpNorm_congr_norm_ae hw (padPair_lip.continuous.comp_aestronglyMeasurable hw)
      (ae_of_all _ fun x => ?_)
    have hz : padPair 0 = 0 := by ext i; fin_cases i <;> rfl
    simpa only [hz,dist_zero_right,Function.comp_apply] using (padPair_dist (w x) 0).symm
  have h : ¬ AEStronglyMeasurable (padPair ∘ w) (dx 1) := by
    intro hp
    have he : readPair ∘ padPair ∘ w = w := by
      funext x
      ext i
      fin_cases i <;> rfl
    apply hw
    rw [← he]
    exact readPair_lip.continuous.comp_aestronglyMeasurable hp
  rw [eLpNorm_of_not_aestronglyMeasurable hw,eLpNorm_of_not_aestronglyMeasurable h]

theorem pair_tv (γ : ℝ) (f : Profile) (p : State) :
    tv2 1 (fun x => p2 γ (f x) - p2 γ p) = tv 1 (soundPair γ ∘ f) := by
  let w := fun x => p2 γ (f x) - p2 γ p
  let F := fun z : State => readPair z - p2 γ p
  let G := fun z => padPair (z + p2 γ p)
  have hF : LipschitzWith 1 F := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    unfold F
    rw [dist_sub_right]
    exact readPair_lip.dist_le_mul u v
  have hG : LipschitzWith 1 G := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    unfold G
    rw [padPair_dist,dist_add_right,NNReal.coe_one,one_mul]
  unfold tv2 tv
  apply le_antisymm
  · apply le_iInf
    rintro ⟨g,hg⟩
    have he : w =ᵐ[dx 1] F ∘ g := by
      unfold SliceEq at hg
      filter_upwards [hg] with x hx
      exact congrArg F hx
    refine (iInf_le (fun r : {r : ℝ → EuclideanSpace ℝ (Fin 2) // w =ᵐ[dx 1] r} =>
      eVariationOn r.val (Ioo 0 1)) ⟨F ∘ g,he⟩).trans ?_
    simpa only [ENNReal.coe_one,one_mul] using
      hF.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ g (Ioo 0 1))
  · apply le_iInf
    rintro ⟨g,hg⟩
    have he : SliceEq 1 (soundPair γ ∘ f) (G ∘ g) := by
      unfold SliceEq
      filter_upwards [hg] with x hx
      change soundPair γ (f x) = padPair (g x + p2 γ p)
      rw [← hx,sub_add_cancel]
      rfl
    refine (iInf_le (fun r : {r : Profile // SliceEq 1 (soundPair γ ∘ f) r} =>
      eVariationOn r.val (Ioo 0 1)) ⟨G ∘ g,he⟩).trans ?_
    simpa only [ENNReal.coe_one,one_mul] using
      hG.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ g (Ioo 0 1))

/-- The two-dimensional acoustic budget including the translation inside TV. -/
theorem pair_norm (γ : ℝ) (f : Profile) (p : State) :
    let w := fun x => p2 γ (f x) - p2 γ p
    eLpNorm w ∞ (dx 1) + tv2 1 w =
      eLpNorm (fun x => soundPair γ (f x) - soundPair γ p) ∞ (dx 1) +
        tv 1 (soundPair γ ∘ f) := by
  intro w
  have he : padPair ∘ w = fun x => soundPair γ (f x) - soundPair γ p := by
    funext x
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact (sub_zero (0:ℝ)).symm
  rw [pair_sup w,he,pair_tv]

end Glass
