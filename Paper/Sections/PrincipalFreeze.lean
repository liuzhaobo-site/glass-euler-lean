import Paper.Sections.FrozenLip
import Paper.Sections.PrincipalSpatial

/-! §9.3. Cancellation of a frozen principal group tested on a spatial interval.
The constant is uniform in the density, interval, group mass, and test. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Matrix.Norms.Operator Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem freeze_pair_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b d m C : ℝ} (hab : a ≤ b) {q φ D : ℝ → ℝ} {A W : ℝ → E}
    (hq : Continuous q) (hm : (∫ x in a..b, q x) = m)
    (hφ : ContinuousOn φ (Icc a b)) (hD : ContinuousOn D (Icc a b))
    (hA : ContinuousOn A (Icc a b)) (hW : ContinuousOn W (Icc a b))
    (hz : (∫ x in a..b, q x • W x) = 0)
    (hb : ∀ x ∈ Icc a b, 0 ≤ q x ∧ |φ x| ≤ 1 ∧ |φ x-φ a| ≤ d ∧
      ‖A x-W x‖ ≤ C * D x ∧ ‖W x‖ ≤ C) :
    ‖∫ x in a..b, (q x * φ x) • A x‖ ≤ C * (d*m + ∫ x in a..b, q x * D x) := by
  have h₁ : IntervalIntegrable (fun x => (q x * φ x) • A x) volume a b :=
    ((hq.continuousOn.mul hφ).smul hA).intervalIntegrable_of_Icc hab
  have h₂ : IntervalIntegrable (fun x => φ a • (q x • W x)) volume a b :=
    (continuousOn_const.smul (hq.continuousOn.smul hW)).intervalIntegrable_of_Icc hab
  have h₃ : IntervalIntegrable (fun x => d * q x) volume a b :=
    (continuous_const.mul hq).intervalIntegrable a b
  have h₄ : IntervalIntegrable (fun x => q x * D x) volume a b :=
    (hq.continuousOn.mul hD).intervalIntegrable_of_Icc hab
  have he : (∫ x in a..b, (q x * φ x) • A x - φ a • (q x • W x)) =
      ∫ x in a..b, (q x * φ x) • A x := by
    rw [intervalIntegral.integral_sub h₁ h₂,intervalIntegral.integral_smul,hz,smul_zero,sub_zero]
  have hv : (∫ x in a..b, C * (d * q x + q x * D x)) =
      C * (d*m + ∫ x in a..b, q x * D x) := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add h₃ h₄,
      intervalIntegral.integral_const_mul,hm]
  rw [← he, ← hv]
  refine intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ ?_) ((h₃.add h₄).const_mul C)
  intro x hx
  obtain ⟨hn,hf,hd,ha,hw⟩ := hb x (Ioc_subset_Icc_self hx)
  rw [mul_smul,smul_comm (φ a),← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]
  have hi : ‖φ x • A x - φ a • W x‖ ≤ C * D x + d*C := by
    rw [show φ x • A x - φ a • W x = φ x • (A x-W x) + (φ x-φ a) • W x by
      rw [smul_sub,sub_smul]; abel]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hf).trans ha)
      (mul_le_mul hd hw (norm_nonneg _) ((abs_nonneg _).trans hd))
  exact (mul_le_mul_of_nonneg_left hi hn).trans_eq (by ring)

variable {γ : ℝ}

theorem principal_freeze (hg : 1 < γ) {P : GasMatrix} (hh : P 0 0 ≠ 0) (hs : P 2 2 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ B : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ ε : ℝ, ε = -1 ∨ ε = 1 → ∀ p v S a b m d : ℝ, a ≤ b →
    ∀ q φ : ℝ → ℝ, Continuous q → (∫ x in a..b, q x) = m → ContinuousOn φ (Icc a b) →
    ∀ (Z R : ℝ → GasMatrix) (c : ℝ → ℝ),
      ContinuousOn Z (Icc a b) → ContinuousOn R (Icc a b) → ContinuousOn c (Icc a b) →
    let W := fun x => principalCurve γ ε p v S m (∫ y in a..x, q y)
    let R₀ := shockField γ ε m
    let c₀ := -ε * acousticC γ p S * chi γ (-ε*m)
    ‖R₀‖ ≤ B → |c₀| ≤ B →
    (∀ x ∈ Icc a b, 0 ≤ q x ∧ |φ x| ≤ 1 ∧ |φ x-φ a| ≤ d ∧
      ‖Z x-P‖ ≤ r ∧ ‖W x-P‖ ≤ r ∧ ‖R x‖ ≤ B ∧ |c x| ≤ B) →
    ‖∫ x in a..b, (q x * φ x) • frozenTerm γ (Z x) (R x) (c x)‖ ≤
      C * (d*m + ∫ x in a..b, q x * (‖Z x-W x‖ + ‖R x-R₀‖ + |c x-c₀|)) := by
  obtain ⟨r,hr,hL⟩ := frozenTerm_lip hg hh hs
  obtain ⟨s,hs',hN⟩ := frozenTerm_bound hg hh hs
  have hc₀ (i j : Fin 3) : ContinuousAt (fun Z : GasMatrix => Z i j) P :=
    (continuous_id.matrix_elem i j).continuousAt
  have hu : ∀ᶠ Z in 𝓝 P, Z 0 0 ≠ 0 ∧ Z 2 2 ≠ 0 :=
    ((hc₀ 0 0).eventually (eventually_ne_nhds hh)).and
      ((hc₀ 2 2).eventually (eventually_ne_nhds hs))
  obtain ⟨t,ht,hK⟩ := nhds_basis_closedBall.mem_iff.mp hu
  refine ⟨min r (min s t),by positivity,?_⟩
  intro B
  obtain ⟨L,hLp,hLip⟩ := hL B
  obtain ⟨N,hNp,hBound⟩ := hN B
  refine ⟨max L (N*B),hLp.trans_le (le_max_left _ _),?_⟩
  intro ε he p v S a b m d hab q φ hq hm hφ Z R c hZ hR hc W R₀ c₀ hR₀ hc₀' hb
  let J := fun x => ∫ y in a..x, q y
  have hJ : Continuous J := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable a x)
      hq.stronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt).continuousAt
  have hW : Continuous W :=
    (continuous_iff_continuousAt.mpr fun x =>
      (principalCurve_deriv γ ε p v S m x).continuousAt).comp hJ
  have hD : ContinuousOn (fun x => ‖Z x-W x‖ + ‖R x-R₀‖ + |c x-c₀|) (Icc a b) :=
    ((hZ.sub hW.continuousOn).norm.add (hR.sub continuousOn_const).norm).add
      (hc.sub continuousOn_const).abs
  have hA : ContinuousOn (fun x => frozenTerm γ (Z x) (R x) (c x)) (Icc a b) := by
    intro x hx
    have hv : Z x ∈ closedBall P t := by
      rw [mem_closedBall,dist_eq_norm]
      exact (le_min_iff.mp (le_min_iff.mp (hb x hx).2.2.2.1).2).2
    have h := frozenTerm_smooth hg (x := (Z x,R x,c x)) (hK hv).1 (hK hv).2
    exact h.continuousAt.comp_continuousWithinAt (f := fun y => (Z y,R y,c y))
      ((hZ x hx).prodMk ((hR x hx).prodMk (hc x hx)))
  have hF : Continuous (fun x => frozenTerm γ (W x) R₀ c₀) :=
    (principal_integrand_continuous hg ε p v S m c₀).comp hJ
  refine freeze_pair_bound hab hq hm hφ hD hA hF.continuousOn
    (principal_spatial_zero hg he p v S hq hm) ?_
  intro x hx
  obtain ⟨hn,hf,hd,hz,hw,hrx,hcx⟩ := hb x hx
  obtain ⟨hz',_⟩ := le_min_iff.mp hz
  obtain ⟨hw',hw''⟩ := le_min_iff.mp hw
  refine ⟨hn,hf,hd,?_,?_⟩
  · exact (hLip _ _ _ _ _ _ hz' hw' hrx hR₀ hcx hc₀').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (hBound _ _ _ (le_min_iff.mp hw'').1 hR₀ hc₀').trans
      ((mul_le_mul_of_nonneg_left hR₀ hNp.le).trans (le_max_right _ _))

end Glass
