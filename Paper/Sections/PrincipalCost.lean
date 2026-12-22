import Paper.Sections.PrincipalFamilyFreeze
import Paper.Sections.PrincipalError

/-! §9.3. Single-group transport cost for a solution of the spatial equation.
The constant is independent of the finite family, interval and mass. -/
open MeasureTheory Set
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem principal_cost {γ B : ℝ} {P : GasMatrix} (hg : 1 < γ)
    (hh : P 0 0 ≠ 0) (hs : P 2 2 ≠ 0) (hB : 0 < B) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ ε : ℝ, ε = -1 ∨ ε = 1 → ∀ p v S a b m d : ℝ, a ≤ b → m ≤ δ →
    ∀ {ι : Type*} (I : Finset ι) (q : ι → ℝ → ℝ) (φ : ℝ → ℝ),
    let Q := fun x => ∑ i ∈ I, q i x
    (∀ i ∈ I, Continuous (q i)) → (∫ x in a..b, Q x) = m → ContinuousOn φ (Icc a b) →
    ∀ (Z : ℝ → GasMatrix) (R : ι → GasMatrix) (c : ι → ℝ) (Rtotal : ℝ → GasMatrix)
      (τ : ℝ → ℝ), ContinuousOn Rtotal (Icc a b) → ContinuousOn τ (Icc a b) →
    (∀ x ∈ Icc a b, HasDerivAt Z (Z x * Rtotal x) x) → Z a = gasMatrix γ p v S →
    let R₀ := shockField γ ε m
    let c₀ := -ε * acousticC γ p S * chi γ (-ε*m)
    ‖R₀‖ ≤ B → |c₀| ≤ B → (∀ i ∈ I, ‖R i‖ ≤ B ∧ |c i| ≤ B) →
    (∀ x ∈ Icc a b, (∀ i ∈ I, 0 ≤ q i x) ∧ |φ x| ≤ 1 ∧ |φ x-φ a| ≤ d ∧
      ‖Z x-P‖ ≤ δ ∧ 0 ≤ τ x ∧
      ‖Rtotal x - Q x • R₀‖ ≤ B*τ x + ∑ i ∈ I, q i x * ‖R i-R₀‖) →
    ‖∫ x in a..b, ∑ i ∈ I, (q i x * φ x) • frozenTerm γ (Z x) (R i) (c i)‖ ≤
      C * (d*m + m*(∫ x in a..b, τ x) +
        ∑ i ∈ I, (∫ x in a..b, q i x) * (‖R i-R₀‖ + |c i-c₀|)) := by
  obtain ⟨r,hr,hf⟩ := principal_family_freeze_speeds hg hh hs
  obtain ⟨L,hL,hfreeze⟩ := hf B
  obtain ⟨δ,K,hδ,hK,hgap⟩ := principal_state_control P hr hB
  refine ⟨min (r/2) (min δ 1),L*(1 + K + K*B),by positivity,by positivity,?_⟩
  intro ε he p v S a b m d hab hm' ι I q φ Q hq hm hφ Z R c Rtotal τ hc hτ hz ha R₀ c₀ hR₀ hc₀ hR hb
  have hQ : Continuous Q := continuous_finsetSum I hq
  have hZ : ContinuousOn Z (Icc a b) := fun x hx => (hz x hx).continuousAt.continuousWithinAt
  have hn (x) (hx : x ∈ Icc a b) := (hb x hx).1
  have hnear (x) (hx : x ∈ Icc a b) := (le_min_iff.mp (hb x hx).2.2.2.1).1
  have hd : 0 ≤ d := (abs_nonneg _).trans (hb a (left_mem_Icc.mpr hab)).2.2.1
  obtain ⟨hmδ,hm₁⟩ := le_min_iff.mp (le_min_iff.mp hm').2
  have hw := hgap hQ (fun x hx => Finset.sum_nonneg (hn x hx)) hm hmδ hR₀ hc hz ha hnear
  let W := fun x => principalCurve γ ε p v S m (∫ y in a..x, Q y)
  have hW : Continuous W := continuous_iff_continuousAt.mpr fun x =>
    (principal_curve_spatial_deriv γ ε p v S m a hQ x).continuousAt
  have hfam := hfreeze ε he p v S a b m d hab I q φ hq hm hφ Z R c hZ hR₀ hc₀ hR (by
    intro x hx
    exact ⟨hn x hx,(hb x hx).2.1,(hb x hx).2.2.1,(hnear x hx).trans (by linarith),
      (hw x hx).1⟩)
  let D := fun i => ‖R i-R₀‖ + |c i-c₀|
  let E := fun x => ‖Rtotal x - Q x • R₀‖
  have hE : ContinuousOn E (Icc a b) := (hc.sub (hQ.smul continuous_const).continuousOn).norm
  have hbound (x) (hx : x ∈ Icc a b) : E x ≤ B*τ x + ∑ i ∈ I, q i x * D i := by
    refine (hb x hx).2.2.2.2.2.trans (add_le_add_right (Finset.sum_le_sum fun i hi => ?_) _)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (hn x hx i hi)
  have herr := principal_error I q D τ (fun x => ‖Z x-W x‖) E hab hd hK hB hm₁ hq hn
    (fun _ _ => add_nonneg (norm_nonneg _) (abs_nonneg _)) hτ (fun x hx => (hb x hx).2.2.2.2.1)
    (hZ.sub hW.continuousOn).norm hE hbound (fun x hx => (hw x hx).2) hm
  rw [mul_assoc L]
  exact hfam.trans (mul_le_mul_of_nonneg_left herr hL.le)

end Glass
