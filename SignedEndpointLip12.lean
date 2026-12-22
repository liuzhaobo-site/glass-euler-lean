import SignedInverseLip12
open Real Set Metric
noncomputable section
namespace Glass.Interaction12

theorem signed_endpoint_lip {γ : ℝ} (hg : 1 < γ) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ p ∈ K, ∀ p' ∈ K, ∀ q q' : ℝ × ℝ × ℝ,
      ‖q‖ ≤ r → ‖q'‖ ≤ r →
      ‖q'-q‖ ≤ C*(‖p'-p‖+‖signedFan γ p' q'-signedFan γ p q‖) := by
  obtain ⟨d,D,hd,hD,hI⟩ := signed_inverse_lip hg hK
  let E := ℝ × ℝ × ℝ
  let B : Set (E × E) := K ×ˢ closedBall 0 1
  have hB : IsCompact B := hK.prod (isCompact_closedBall _ _)
  have hf : ContDiff ℝ 1 (Function.uncurry (signedFan γ)) := (signedFan_reg hg).of_le (by decide)
  obtain ⟨J,hJ⟩ := hf.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hB
  refine ⟨min d 1,D*((J:ℝ)+1),by positivity,by positivity,?_⟩
  intro p hp p' hp' q q' hq hq'
  have h := hI p' hp' q' q (hq'.trans (min_le_left _ _)) (hq.trans (min_le_left _ _))
  have hq₁ : q ∈ closedBall (0:E) 1 := mem_closedBall_zero_iff.mpr (hq.trans (min_le_right _ _))
  have hJ' := hJ.norm_sub_le (show (p,q) ∈ B from ⟨hp,hq₁⟩) (show (p',q) ∈ B from ⟨hp',hq₁⟩)
  have hh : ‖signedFan γ p q-signedFan γ p' q‖ ≤ (J:ℝ)*‖p'-p‖ := by
    rw [norm_sub_rev p' p]
    have hnorm : ‖(p,q)-(p',q)‖ = ‖p-p'‖ := by
      rw [Prod.norm_def]
      change max ‖p-p'‖ ‖q-q‖ = _
      rw [sub_self,norm_zero,max_eq_left (norm_nonneg _)]
    change ‖signedFan γ p q-signedFan γ p' q‖ ≤ (J:ℝ)*‖(p,q)-(p',q)‖ at hJ'
    rwa [hnorm] at hJ'
  have h₂ := (norm_sub_le_norm_sub_add_norm_sub (signedFan γ p' q') (signedFan γ p q) (signedFan γ p' q)).trans (add_le_add le_rfl hh)
  refine h.trans ((mul_le_mul_of_nonneg_left h₂ hD.le).trans ?_)
  nlinarith [mul_nonneg (mul_nonneg hD.le J.coe_nonneg) (norm_nonneg (signedFan γ p' q'-signedFan γ p q)),
    mul_nonneg hD.le (norm_nonneg (p'-p))]
end Glass.Interaction12
