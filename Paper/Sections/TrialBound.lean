import Paper.Sections.TrialSystem
import Paper.Sections.StateInverse
import Paper.Sections.ImageVariation

/-! Uniform-in-mesh estimates for a trial satisfying the equations
and the total and stationary mass bounds. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Matrix.Norms.Operator ENNReal Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

private theorem uniform_small {a b c d e r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V ∈ Icc (0:ℝ) δ,
      a*V ≤ 1/2 ∧ b*V ≤ 1/2 ∧ c*V ≤ 1/2 ∧ d*V^3 ≤ s ∧ e*V ≤ r := by
  have h (k : ℝ) (n : ℕ) (hn : 0 < n) (y : ℝ) (hy : 0 < y) :
      ∀ᶠ V in 𝓝 (0:ℝ), k*V^n < y :=
    (show Continuous (fun V : ℝ => k*V^n) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simp [zero_pow hn.ne',hy]))
  have hp : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨δ,hδ,H⟩ := nhds_basis_closedBall.mem_iff.mp ((h a 1 one_pos _ hp).and
    ((h b 1 one_pos _ hp).and ((h c 1 one_pos _ hp).and
      ((h d 3 (by decide) _ hs).and (h e 1 one_pos _ hr)))))
  refine ⟨δ,hδ,fun V hv => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := H (show V ∈ closedBall (0:ℝ) δ by
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hv.1]
    exact hv.2)
  simp only [pow_one] at h₁ h₂ h₃ h₅
  exact ⟨h₁.le,h₂.le,h₃.le,h₄.le,h₅.le⟩

theorem trialBound {γ H J : ℝ} (hg : 1 < γ) {p : State} (hp : Physical γ p)
    (hH : 0 ≤ H) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ V ∈ Icc (0:ℝ) δ,
    ∀ {ι : Type} [Fintype ι] {U : Path} {A : ℝ → GasMatrix} {q : ℝ → ι → ℝ → ℝ}
        {c : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix}, TrialSystem γ H V J p U A q c R →
    ∀ t ∈ Icc 0 H, (∀ x, |entropy γ (U t x)-entropy γ p| ≤ C*V^3) ∧
      (∃ a ∈ Icc (0:ℝ) (C*V), (∀ x, ‖U t x-p‖ ≤ a) ∧
        eVariationOn (U t) univ ≤ ENNReal.ofReal (C*V-a)) ∧
      ∀ L : ℝ, Near L p (C*V) (U t) := by
  obtain ⟨r,B,hr,hB,hL⟩ := state_matrix_inverse_lip hg hp
  obtain ⟨K,hK,hG⟩ := label_bounds hg
  have hb := fun M h => (hG M h).1
  let P := stateMatrix γ p
  let D := 16*H*‖P‖*K + 8*‖P‖*K
  let E := 16*shockCoeff γ+J + 2*H*(4*‖P‖)*(32*shockCoeff γ)/P 2 2
  have ht : 0 < P 2 2 := Real.exp_pos _
  obtain ⟨δ,hδ,hsmall⟩ := uniform_small (a := 2) (b := 2*K) (c := 8*H*K)
    (d := H*(4*‖P‖)*(32*shockCoeff γ)) (e := D) hr (half_pos ht)
  let C := max E (1+B*D+B*(4*‖P‖*(2*K)))
  have hD : 0 ≤ D := by unfold D; positivity
  have hC : 0 < C := lt_max_of_lt_right (by positivity)
  refine ⟨δ,C,hδ,hC,?_⟩
  intro V hv ι inst U A q c R sys t ht'
  obtain ⟨hs,hk,hw,he,hr'⟩ := hsmall V hv
  have hv₀ := hv.1
  have hz := (sys.drift hH hK hv₀ hs hb hk hw t ht').2.2
  have hnear (x) := (hz x).2.2.trans hr'
  have hphys := sys.physical t ht'
  have hu (x) : ‖U t x-p‖ ≤ B*D*V := by
    rw [mul_assoc]
    exact (hL _ _ (hphys x) hp (hnear x) (by simpa using hr.le)).trans
      (mul_le_mul_of_nonneg_left (hz x).2.2 hB.le)
  obtain ⟨hi,hint⟩ := mix_integral (q t) (R t) (fun i => (sys.density t ht' i).2.1)
    (fun i => (sys.density t ht' i).2.2) hK (sys.fields hs hb t ht') (sys.mass t ht')
  have hvar := matrix_variation (Z := fun x => stateMatrix γ (U t x))
    (U := U t) (R := fun x => mixR (fun i => q t i x) (R t)) hB.le
    (by positivity : 0 ≤ 4*‖P‖) (fun x => (hz x).1) (sys.spatial t ht') hi hint
    (fun x y => hL _ _ (hphys x) (hphys y) (hnear x) (hnear y))
  have hcost : B*(4*‖P‖*(2*K*V)) ≤ C*V-B*D*V := by
    have hC' : 1+B*D+B*(4*‖P‖*(2*K)) ≤ C := le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_right hC' hv₀,hv₀]
  have ha : B*D*V ∈ Icc (0:ℝ) (C*V) :=
    ⟨by positivity,sub_nonneg.mp ((by positivity : 0 ≤ B*(4*‖P‖*(2*K*V))).trans hcost)⟩
  have hv' := hvar.trans (ENNReal.ofReal_le_ofReal hcost)
  refine ⟨fun x => (sys.entropy_bound hg hH hK hv₀ hs hb hk hw he t ht' x).trans
    (mul_le_mul_of_nonneg_right (le_max_left E _) (by positivity)),⟨_,ha,hu,hv'⟩,?_⟩
  intro L
  exact near_limit ha hu ((eVariationOn.mono _ (subset_univ _)).trans hv')

end Glass
