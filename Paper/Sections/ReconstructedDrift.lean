import Paper.Sections.MeanDrift
import Paper.Sections.FluxIntegral

/-! §8.2. Apply (7.3) to the finite label fields. Closing the estimate
at a maximum of the continuous mean removes any assumed uniform bound
on the state or mean. -/
open Set MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
set_option backward.isDefEq.respectTransparency false
attribute [local instance] gasMatrixOpTopology

variable {H K V : ℝ} {P : GasMatrix} {A : ℝ → GasMatrix}
    {Z Φ : ℝ → ℝ → GasMatrix}

theorem reconstructed_mean (hH : 0 ≤ H) (hK : 0 < K) (hv : 0 ≤ V)
    (hs : 2*K*V ≤ 1/2) (ht : 8*H*K*V ≤ 1/2)
    (ha : AbsolutelyContinuousOnInterval A 0 H) (h₀ : A 0 = P)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 H), deriv A t = -(∫ x in (0:ℝ)..1, Z t x * Φ t x))
    (hz : ∀ t ∈ Icc 0 H, Continuous (Z t) ∧ Continuous (Φ t) ∧
      (∀ x, ‖Z t x-A t‖ ≤ 2*‖A t‖*(2*K*V)) ∧ Integrable (Φ t) ∧
      (∫ x, ‖Φ t x‖) ≤ 4*K*V) :
    ∀ t ∈ Icc 0 H, ‖A t‖ ≤ 2*‖P‖ ∧ ‖A t-P‖ ≤ 16*H*‖P‖*K*V ∧
    ∀ x, ‖Z t x‖ ≤ 4*‖P‖ ∧ ‖Z t x-A t‖ ≤ 8*‖P‖*K*V ∧
      ‖Z t x-P‖ ≤ (16*H*‖P‖*K + 8*‖P‖*K)*V := by
  have hc := ha.continuousOn.norm
  rw [uIcc_of_le hH] at hc
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hH) hc
  have hB (t) (h : t ∈ Icc 0 H) (x : ℝ) : ‖Z t x‖ ≤ 2*‖A u‖ := by
    have hl := ((hz t h).2.2.1 x).trans
      (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*‖A t‖))
    have hm : ‖A t‖ ≤ ‖A u‖ := hmax h
    linarith only [hl,hm,norm_sub_norm_le (Z t x) (A t)]
  have hdrift := mean_drift hH (show 0 ≤ 2*‖A u‖ by positivity)
    (show 0 ≤ 4*K by positivity) hv ha h₀ hd (fun t h =>
      ⟨(hz t h).1,(hz t h).2.1,hB t h,(hz t h).2.2.2⟩)
  have hmax' : ‖A u‖ ≤ 2*‖P‖ := by
    linarith only [norm_sub_norm_le (A u) P,hdrift u hu,
      mul_le_mul_of_nonneg_left ht (norm_nonneg (A u))]
  intro t h
  have hm : ‖A t‖ ≤ 2*‖P‖ := (show ‖A t‖ ≤ ‖A u‖ from hmax h).trans hmax'
  have h₁ : ‖A t-P‖ ≤ 16*H*‖P‖*K*V := by
    linarith only [hdrift t h,mul_le_mul_of_nonneg_right hmax'
      (by positivity : 0 ≤ H*K*V)]
  refine ⟨hm,h₁,?_⟩
  intro x
  have h₂ : ‖Z t x-A t‖ ≤ 8*‖P‖*K*V := by
    linarith only [(hz t h).2.2.1 x,mul_le_mul_of_nonneg_right hm
      (by positivity : 0 ≤ K*V)]
  exact ⟨by linarith only [hB t h x,hmax'],h₂,
    (norm_sub_le_norm_sub_add_norm_sub _ (A t) _).trans
      ((add_le_add h₂ h₁).trans_eq (by ring))⟩

/-- The complete drift estimate for the fields R and Φ in (7.3).
K bounds the generators and does not depend on the finite index set. -/
theorem reconstructed_drift {ι : Type*} [Fintype ι]
    (hH : 0 ≤ H) (hK : 0 < K) (hv : 0 ≤ V)
    (hs : 2*K*V ≤ 1/2) (ht : 8*H*K*V ≤ 1/2)
    (q : ℝ → ι → ℝ → ℝ) (c : ℝ → ι → ℝ) (R : ℝ → ι → GasMatrix)
    (hq : ∀ t ∈ Icc 0 H, (∀ i, Continuous (q t i)) ∧ (∀ i x, 0 ≤ q t i x) ∧
      (∀ i, Integrable (q t i)) ∧ (∀ i, |c t i| ≤ 2) ∧
      (∀ i, ‖R t i‖ ≤ K) ∧ (∑ i, ∫ x, q t i x) ≤ 2*V)
    (ha : AbsolutelyContinuousOnInterval A 0 H) (h₀ : A 0 = P)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 H), deriv A t =
      -(∫ x in (0:ℝ)..1, Z t x * mixPhi (fun i => q t i x) (c t) (R t)))
    (hz : ∀ t ∈ Icc 0 H, ∀ x, HasDerivAt (Z t)
      (Z t x * mixR (fun i => q t i x) (R t)) x)
    (hm : ∀ t ∈ Icc 0 H, (∫ x in Ioo (0:ℝ) 1, Z t x) = A t) :
    ∀ t ∈ Icc 0 H, ‖A t‖ ≤ 2*‖P‖ ∧ ‖A t-P‖ ≤ 16*H*‖P‖*K*V ∧
    ∀ x, ‖Z t x‖ ≤ 4*‖P‖ ∧ ‖Z t x-A t‖ ≤ 8*‖P‖*K*V ∧
      ‖Z t x-P‖ ≤ (16*H*‖P‖*K + 8*‖P‖*K)*V := by
  refine reconstructed_mean (Φ := fun t x => mixPhi (fun i => q t i x) (c t) (R t))
    hH hK hv hs ht ha h₀ hd ?_
  intro t h
  obtain ⟨hc,hn,hi,hvel,hb,hv'⟩ := hq t h
  obtain ⟨h₁,h₂,h₃⟩ := mixPhi_integral (q t) (c t) (R t) hc hn hi hvel hK hb hv'
  obtain ⟨h₄,h₅⟩ := mix_integral (q t) (R t) hn hi hK hb hv'
  have hr : Continuous (fun x => mixR (fun i => q t i x) (R t)) :=
    continuous_finsetSum _ (fun i _ => (hc i).smul continuous_const)
  exact ⟨continuous_iff_continuousAt.mpr (fun x => (hz t h x).continuousAt), h₁,
    reconstruct_bound (hz t h) hr h₄ h₅ hs (hm t h), h₂, h₃⟩

end Glass
