import Paper.Sections.Restore

/-! §6.2. Align the two terminal profiles at a matched material point. -/
open Set MeasureTheory Filter Real Metric
noncomputable section
namespace Glass
variable {γ L ρ T δ D : ℝ} {p u v : State} {U : Path}

theorem state_eq_entropy (hg : 1 < γ) (hu : Physical γ u) (hv : Physical γ v)
    (hp : pressure γ u = pressure γ v) (hw : u 1 = v 1)
    (hs : entropy γ u = entropy γ v) : u = v := by
  change log (pressure γ u * u 0 ^ γ) = log (pressure γ v * v 0 ^ γ) at hs
  rw [log_mul hu.2.ne' (rpow_pos_of_pos hu.1 _).ne', log_rpow hu.1,
    log_mul hv.2.ne' (rpow_pos_of_pos hv.1 _).ne', log_rpow hv.1, hp] at hs
  have ht := mul_left_cancel₀ (one_pos.trans hg).ne' (add_left_cancel hs)
  have he : u 0 = v 0 := by
    simpa only [exp_log hu.1,exp_log hv.1] using congrArg exp ht
  have h : primitive γ u = primitive γ v := by unfold primitive; rw [he,hw,hp]
  exact (conserved_primitive hg hu).symm.trans
    ((congrArg (conserved γ) h).trans (conserved_primitive hg hv))

theorem normalized_contact (hg : 1 < γ) (hp : Physical γ p) (hu : Physical γ u)
    (hP : pressure γ u = pressure γ p) (hw : u 1 = p 1) :
    Physical γ (normalized γ p u) ∧ pressure γ (normalized γ p u) = 1 ∧
      normalized γ p u 1 = 0 ∧ entropy γ (normalized γ p u) =
      entropy γ (reference γ) + (entropy γ u - entropy γ p) := by
  have ha := div_pos (one_pos.trans hg) hp.1
  have hb := inv_pos.mpr hp.2
  refine ⟨(unit_physical ha hb γ _ u).mpr hu,?_,?_,?_⟩
  · rw [normalized,unit_pressure ha hb,hP,inv_mul_cancel₀ hp.2.ne']
  · change √((γ / p 0)*(pressure γ p)⁻¹)*u 1 + unitShift γ p = 0
    rw [hw,unitShift,add_neg_cancel]
  · rw [← normalized_eq hg hp,normalized,unit_entropy ha hb hu,unit_entropy ha hb hp]
    ring

theorem normalize_match (hg : 1 < γ) (hu : Physical γ u) (hv : Physical γ v)
    {x y : State} (hx : Physical γ x) (hy : Physical γ y)
    (hp : pressure γ x = pressure γ u) (hq : pressure γ y = pressure γ v)
    (hw : x 1 = u 1) (hz : y 1 = v 1)
    (he : entropy γ x - entropy γ y = entropy γ u - entropy γ v) :
    normalized γ u x = normalized γ v y := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := normalized_contact hg hu hx hp hw
  obtain ⟨h₅,h₆,h₇,h₈⟩ := normalized_contact hg hv hy hq hz
  exact state_eq_entropy hg h₁ h₅ (h₂.trans h₆.symm) (h₃.trans h₇.symm)
    (by rw [h₄,h₈]; linarith)


def ContactMatch (γ L : ℝ) (f g : Profile) : Prop :=
  ∃ P Q v w d : ℝ, ∀ᵐ x ∂dx L, pressure γ (f x) = P ∧ pressure γ (g x) = Q ∧
    f x 1 = v ∧ g x 1 = w ∧ entropy γ (f x) - entropy γ (g x) = d

theorem align_contacts {f g : Profile} (hg : 1 < γ) (hL : 0 < L) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hf : Near L p ρ f) (hg' : Near L p ρ g)
    (he : ContactMatch γ L f g)
    (hs : ∀ᵐ x ∂dx L, |entropy γ (f x) - entropy γ p| ≤ δ)
    (ht : ∀ᵐ x ∂dx L, |entropy γ (g x) - entropy γ p| ≤ δ) :
    ∃ u v : State, u ∈ closedBall p ρ ∧ v ∈ closedBall p ρ ∧
      |entropy γ u - entropy γ p| ≤ δ ∧ |entropy γ v - entropy γ p| ≤ δ ∧
      SliceEq L (normalized γ u ∘ f) (normalized γ v ∘ g) := by
  obtain ⟨P,Q,a,b,d,h⟩ := he
  have hμ : dx L univ ≠ 0 := by
    rw [dx, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hL).ne'
  have H := (near_ae hr.le hf).and ((near_ae hr.le hg').and h)
  obtain ⟨x,_,⟨hx,hy,hP,hQ,ha,hb,hd⟩,h₁,h₂⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hμ (ae_restrict_of_ae (H.and (hs.and ht)))
  have hx' : f x ∈ closedBall p ρ := mem_closedBall.mpr (by rwa [dist_eq_norm])
  have hy' : g x ∈ closedBall p ρ := mem_closedBall.mpr (by rwa [dist_eq_norm])
  refine ⟨f x,g x,hx',hy',h₁,h₂,?_⟩
  filter_upwards [H] with y h'
  obtain ⟨h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h'
  exact normalize_match hg (hk hx') (hk hy') (hk (mem_closedBall.mpr (by rwa [dist_eq_norm])))
    (hk (mem_closedBall.mpr (by rwa [dist_eq_norm]))) (h₅.trans hP.symm) (h₆.trans hQ.symm)
    (h₇.trans ha.symm) (h₈.trans hb.symm) (h₉.trans hd.symm)

end Glass
