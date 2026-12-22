import Next.FanDivision

open Real Set
namespace Glass

noncomputable def characteristicEntropy (γ ε : ℝ) (E : State → ℝ)
    (q v S : ℝ) := fderiv ℝ E (gasState γ q v S)
      (gasTangent γ q v S ε (exp q / acousticC γ q S) 0)

/-- The defect for a rarefaction front of speed s is controlled by
the spread of characteristic speeds over its own integral curve. -/
theorem rarefaction_defect {γ ε : ℝ} (hg : 1 < γ) (he : ε^2 = 1)
    {E Q : State → ℝ} (h : EntropyPair γ E Q)
    (q v S s : ℝ) {σ δ M : ℝ} (hs : 0 ≤ σ)
    (hc : ∀ r ∈ Icc (0:ℝ) σ, |ε * acousticC γ (simpleQ ε q r) S - s| ≤ δ)
    (hM : ∀ r ∈ Icc (0:ℝ) σ,
      |characteristicEntropy γ ε E (simpleQ ε q r) (simpleV γ ε q v S r) S| ≤ M) :
    let u := gasState γ q v S
    let w := gasState γ (simpleQ ε q σ) (simpleV γ ε q v S σ) S
    |Q w - Q u - s * (E w - E u)| ≤ δ * M * σ := by
  intro u w
  let a := simpleQ ε q
  let b := simpleV γ ε q v S
  let F := fun r => gasState γ (a r) (b r) S
  let D := fun r => Q (F r) - s * E (F r)
  have hd (r : ℝ) : HasDerivAt D ((ε * acousticC γ (a r) S - s) *
      characteristicEntropy γ ε E (a r) (b r) S) r := by
    have hv := simpleV_deriv hg he q v S r
    rw [← pressure_div_c hg] at hv
    have hF := gasState_deriv (simpleQ_deriv ε q r) hv (hasDerivAt_const r S) γ
    have hp := gasState_physical hg (a r) (b r) S
    have hE := (h.1.contDiffAt ((physical_open hg).mem_nhds hp)).differentiableAt (by simp)
    have hQ := (h.2.1.contDiffAt ((physical_open hg).mem_nhds hp)).differentiableAt (by simp)
    have dE := hE.hasFDerivAt.comp_hasDerivAt r hF
    have dQ := hQ.hasFDerivAt.comp_hasDerivAt r hF
    rw [h.2.2.2 _ hp,ContinuousLinearMap.comp_apply,(acoustic_eigen hg he (a r) (b r) S).2,
      map_smul,smul_eq_mul] at dQ
    rw [sub_mul]
    exact dQ.sub (dE.const_mul s)
  have hb (r) (hr : r ∈ Icc (0:ℝ) σ) : ‖deriv D r‖ ≤ δ*M := by
    rw [(hd r).deriv,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hc r hr) (hM r hr) (abs_nonneg _) ((abs_nonneg _).trans (hc r hr))
  have hm := (convex_Icc (0:ℝ) σ).norm_image_sub_le_of_norm_deriv_le
    (fun r _ => (hd r).differentiableAt) hb (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs)
  have h₀ : F 0 = u := by simp [F,a,b,u]
  rw [Real.norm_eq_abs,sub_zero,Real.norm_eq_abs,abs_of_nonneg hs] at hm
  change |Q w - s * E w - (Q (F 0) - s * E (F 0))| ≤ _ at hm
  rw [h₀] at hm
  rw [show Q w - Q u - s * (E w - E u) = Q w - s * E w - (Q u - s * E u) by ring]
  exact hm

end Glass

