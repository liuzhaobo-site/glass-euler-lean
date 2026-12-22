import Paper.Sections.PrincipalReference

/-! §9.3. Freeze a principal group using cumulative total density. Each
label keeps its own generator. The comparison with the Rankine–Hugoniot
reference also allows a speed error, as in the transverse correction. -/
open MeasureTheory Set Metric
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ : ℝ} {P : GasMatrix}

theorem principal_family_freeze_speeds (hg : 1 < γ) (hh : P 0 0 ≠ 0) (hs : P 2 2 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ B : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ ε : ℝ, ε = -1 ∨ ε = 1 → ∀ p v S a b m d : ℝ, a ≤ b →
    ∀ {ι : Type*} (I : Finset ι) (q : ι → ℝ → ℝ) (φ : ℝ → ℝ),
    let Q := fun x => ∑ i ∈ I, q i x
    (∀ i ∈ I, Continuous (q i)) → (∫ x in a..b, Q x) = m → ContinuousOn φ (Icc a b) →
    ∀ (Z : ℝ → GasMatrix) (R : ι → GasMatrix) (c : ι → ℝ), ContinuousOn Z (Icc a b) →
    let W := fun x => principalCurve γ ε p v S m (∫ y in a..x, Q y)
    let R₀ := shockField γ ε m
    let c₀ := -ε * acousticC γ p S * chi γ (-ε*m)
    ‖R₀‖ ≤ B → |c₀| ≤ B → (∀ i ∈ I, ‖R i‖ ≤ B ∧ |c i| ≤ B) →
    (∀ x ∈ Icc a b, (∀ i ∈ I, 0 ≤ q i x) ∧ |φ x| ≤ 1 ∧ |φ x-φ a| ≤ d ∧
      ‖Z x-P‖ ≤ r ∧ ‖W x-P‖ ≤ r) →
    ‖∫ x in a..b, ∑ i ∈ I, (q i x * φ x) • frozenTerm γ (Z x) (R i) (c i)‖ ≤
      C * (d*m + ∫ x in a..b, Q x * ‖Z x-W x‖ +
        ∑ i ∈ I, q i x * (‖R i-R₀‖ + |c i-c₀|)) := by
  obtain ⟨r,hr,hf⟩ := principal_freeze hg hh hs
  obtain ⟨s,hs',hl⟩ := frozenTerm_lip hg hh hs
  refine ⟨min r s,lt_min hr hs',?_⟩
  intro B
  obtain ⟨K,hK,hfr⟩ := hf B
  obtain ⟨L,hL,hLip⟩ := hl B
  refine ⟨max K L,hK.trans_le (le_max_left _ _),?_⟩
  intro ε he p v S a b m d hab ι I q φ Q hq hm hφ Z R c hZ W R₀ c₀ hR₀ hc₀ hR hb
  have hQ : Continuous Q := continuous_finsetSum I hq
  have hW : Continuous W := by
    have hJ : Continuous (fun x => ∫ y in a..x, Q y) := by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      exact (intervalIntegral.integral_hasDerivAt_right (hQ.intervalIntegrable a x)
        hQ.stronglyMeasurable.stronglyMeasurableAtFilter hQ.continuousAt).continuousAt
    exact (continuous_iff_continuousAt.mpr fun x =>
      (principalCurve_deriv γ ε p v S m x).continuousAt).comp hJ
  have hnear (x) (hx : x ∈ Icc a b) := (le_min_iff.mp (hb x hx).2.2.2.1).2
  have hcont (U : GasMatrix) (u : ℝ) (hU : ‖U‖ ≤ B) (hu : |u| ≤ B) :
      ContinuousOn (fun x => frozenTerm γ (Z x) U u) (Icc a b) := by
    have hlip : LipschitzOnWith L.toNNReal (fun Y => frozenTerm γ Y U u) (closedBall P s) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro Y hY Y' hY'
      rw [mem_closedBall,dist_eq_norm] at hY hY'
      rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ hL.le]
      simpa only [sub_self,norm_zero,abs_zero,add_zero] using
        hLip Y Y' U U u u hY hY' hU hU hu hu
    exact hlip.continuousOn.comp hZ fun x hx => by
      rw [mem_closedBall,dist_eq_norm]
      exact hnear x hx
  have href : ‖∫ x in a..b, (Q x * φ x) • frozenTerm γ (Z x) R₀ c₀‖ ≤
      K * (d*m + ∫ x in a..b, Q x * ‖Z x-W x‖) := by
    have h := hfr ε he p v S a b m d hab Q φ hQ hm hφ Z (fun _ => R₀) (fun _ => c₀)
      hZ continuousOn_const continuousOn_const hR₀ hc₀
    have h' := h (by
      intro x hx
      obtain ⟨hn,hu,hd,hz,hw⟩ := hb x hx
      exact ⟨Finset.sum_nonneg hn,hu,hd,(le_min_iff.mp hz).1,(le_min_iff.mp hw).1,hR₀,hc₀⟩)
    simpa only [R₀,c₀,sub_self,norm_zero,abs_zero,add_zero] using h'
  let D := fun i => ‖R i-R₀‖ + |c i-c₀|
  have hdiff (x) (hx : x ∈ Icc a b) (i) (hi : i ∈ I) :
      ‖frozenTerm γ (Z x) (R i) (c i) - frozenTerm γ (Z x) R₀ c₀‖ ≤ L * D i := by
    have hz := hnear x hx
    simpa only [D,sub_self,norm_zero,zero_add] using
      hLip _ _ _ _ _ _ hz hz (hR i hi).1 hR₀ (hR i hi).2 hc₀
  have h := principal_reference (A := fun i x => frozenTerm γ (Z x) (R i) (c i))
    (A₀ := fun x => frozenTerm γ (Z x) R₀ c₀) hab hq (fun x hx => (hb x hx).1)
    hφ (fun x hx => (hb x hx).2.1) (fun i hi => hcont _ _ (hR i hi).1 (hR i hi).2)
    (hcont _ _ hR₀ hc₀) hdiff href
  have hi : IntervalIntegrable (fun x => Q x * ‖Z x-W x‖) volume a b :=
    (hQ.continuousOn.mul (hZ.sub hW.continuousOn).norm).intervalIntegrable_of_Icc hab
  have hj : IntervalIntegrable (fun x => ∑ i ∈ I, q i x * D i) volume a b :=
    (continuous_finsetSum I fun i hi => (hq i hi).mul continuous_const).intervalIntegrable a b
  have hn := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans href) hK
  have hn' : 0 ≤ ∫ x in a..b, ∑ i ∈ I, q i x * D i :=
    intervalIntegral.integral_nonneg hab fun x hx => Finset.sum_nonneg fun i hi =>
      mul_nonneg ((hb x hx).1 i hi) (add_nonneg (norm_nonneg _) (abs_nonneg _))
  refine h.trans ?_
  rw [intervalIntegral.integral_add hi hj,← add_assoc,mul_add (max K L)]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hn')

theorem principal_family_freeze (hg : 1 < γ) (hh : P 0 0 ≠ 0) (hs : P 2 2 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ B : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ ε : ℝ, ε = -1 ∨ ε = 1 → ∀ p v S a b m d : ℝ, a ≤ b →
    ∀ {ι : Type*} (I : Finset ι) (q : ι → ℝ → ℝ) (φ : ℝ → ℝ),
    let Q := fun x => ∑ i ∈ I, q i x
    (∀ i ∈ I, Continuous (q i)) → (∫ x in a..b, Q x) = m → ContinuousOn φ (Icc a b) →
    ∀ (Z : ℝ → GasMatrix) (R : ι → GasMatrix), ContinuousOn Z (Icc a b) →
    let W := fun x => principalCurve γ ε p v S m (∫ y in a..x, Q y)
    let R₀ := shockField γ ε m
    let c₀ := -ε * acousticC γ p S * chi γ (-ε*m)
    ‖R₀‖ ≤ B → |c₀| ≤ B → (∀ i ∈ I, ‖R i‖ ≤ B) →
    (∀ x ∈ Icc a b, (∀ i ∈ I, 0 ≤ q i x) ∧ |φ x| ≤ 1 ∧ |φ x-φ a| ≤ d ∧
      ‖Z x-P‖ ≤ r ∧ ‖W x-P‖ ≤ r) →
    ‖∫ x in a..b, ∑ i ∈ I, (q i x * φ x) • frozenTerm γ (Z x) (R i) c₀‖ ≤
      C * (d*m + ∫ x in a..b, Q x * ‖Z x-W x‖ + ∑ i ∈ I, q i x * ‖R i-R₀‖) := by
  obtain ⟨r,hr,hu⟩ := principal_family_freeze_speeds hg hh hs
  refine ⟨r,hr,fun B => ?_⟩
  obtain ⟨C,hC,hf⟩ := hu B
  refine ⟨C,hC,?_⟩
  intro ε he p v S a b m d hab ι I q φ Q hq hm hφ Z R hZ W R₀ c₀ hR₀ hc₀ hR hb
  simpa only [c₀,sub_self,abs_zero,add_zero] using
    hf ε he p v S a b m d hab I q φ hq hm hφ Z R (fun _ => c₀) hZ hR₀ hc₀
      (fun i hi => ⟨hR i hi,hc₀⟩) hb

end Glass
