import Paper.Sections.Transverse
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! §8.2, (8.2). Integrating the transverse estimate against a translated
probability density gives a quadratic estimate for two distinct families. -/

noncomputable section
namespace Glass
open MeasureTheory Set Function
variable {H g : ℝ}

/-- One translated shape tested against a nonnegative transverse density Q. -/
theorem interaction_one {Y m φ : ℝ → ℝ} {Q : ℝ → ℝ → ℝ} {M B : ℝ}
    (hY : ContinuousOn Y (Icc 0 H))
    (hm : ContinuousOn m (Icc 0 H)) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Icc 0 H, m t ≤ M)
    (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ x, 0 ≤ φ x) (hp : (∫ x, φ x) = 1)
    (hQ : ContinuousOn (uncurry Q) (Icc 0 H ×ˢ univ))
    (hQn : ∀ t ∈ Icc 0 H, ∀ x, 0 ≤ Q t x)
    (htrans : ∀ z, (∫ t in Icc 0 H, Q t (Y t + z)) ≤ B) :
    IntegrableOn (fun t => ∫ x, m t * φ (x - Y t) * Q t x) (Icc 0 H) ∧
    (∫ t in Icc 0 H, ∫ x, m t * φ (x - Y t) * Q t x) ≤ M * B := by
  let K := tsupport φ
  let G := fun t z => m t * φ z * Q t (Y t + z)
  have hEq (t : ℝ) :
      (∫ x, m t * φ (x - Y t) * Q t x) = ∫ z in K, G t z := by
    rw [← integral_add_left_eq_self (fun x => m t * φ (x-Y t) * Q t x) (Y t)]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := G t) (fun z hz => by
      simp only [G, image_eq_zero_of_notMem_tsupport hz, mul_zero, zero_mul])]
    simp only [G, add_sub_cancel_left]
  have hint : Integrable (uncurry G) ((volume.restrict (Icc 0 H)).prod
      (volume.restrict K)) := by
    rw [Measure.prod_restrict, ← IntegrableOn]
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod hk) ?_
    have hY' := hY.comp (f := Prod.fst) continuous_fst.continuousOn
      (show MapsTo Prod.fst (Icc (0 : ℝ) H ×ˢ K) (Icc 0 H) from fun _ h => h.1)
    have hm' := hm.comp (f := Prod.fst) continuous_fst.continuousOn
      (show MapsTo Prod.fst (Icc (0 : ℝ) H ×ˢ K) (Icc 0 H) from fun _ h => h.1)
    have hq' := hQ.comp (f := fun p : ℝ × ℝ => (p.1,Y p.1+p.2))
      (continuousOn_fst.prodMk (hY'.add continuousOn_snd))
      (fun _ h => ⟨h.1, mem_univ _⟩)
    exact (hm'.mul (hc.comp continuous_snd).continuousOn).mul hq'
  simp_rw [hEq]
  refine ⟨hint.integral_prod_left, ?_⟩
  rw [integral_integral_swap hint]
  have htest : IntegrableOn (fun z => M * B * φ z) K volume :=
    (integrable_of_integral_eq_one hp).const_mul (M*B) |>.integrableOn
  have hpre (z : ℝ) : (∫ t in Icc 0 H, G t z) ≤ M * B * φ z := by
    have hqz : ContinuousOn (fun t => Q t (Y t + z)) (Icc 0 H) :=
      hQ.comp (f := fun t => (t, Y t + z)) (continuousOn_id.prodMk (hY.add continuousOn_const))
        (fun _ h => ⟨h, mem_univ _⟩)
    have hint1 : IntegrableOn (fun t => G t z) (Icc 0 H) volume :=
      ((hm.mul continuousOn_const).mul hqz).integrableOn_Icc
    have hint2 : IntegrableOn (fun t => M * φ z * Q t (Y t + z)) (Icc 0 H) volume :=
      (continuousOn_const.mul hqz).integrableOn_Icc
    refine (setIntegral_mono_on hint1 hint2 measurableSet_Icc (fun t ht =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hbound t ht) (hn z))
        (hQn t ht _))).trans ?_
    rw [integral_const_mul, mul_right_comm M B]
    exact mul_le_mul_of_nonneg_left (htrans z) (mul_nonneg hM (hn z))
  refine (setIntegral_mono_on hint.integral_prod_right htest (isClosed_tsupport φ).measurableSet
    (fun z _ => hpre z)).trans_eq ?_
  rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => image_eq_zero_of_notMem_tsupport hx), hp, mul_one]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def bandDensity (X m φ : ι → ℝ → ℝ) (t x : ℝ) :=
  ∑ i, m i t * φ i (x - X i t)

theorem bandDensity_continuous {X m φ : ι → ℝ → ℝ}
    (hX : ∀ i, ContinuousOn (X i) (Icc 0 H))
    (hm : ∀ i, ContinuousOn (m i) (Icc 0 H))
    (hc : ∀ i, Continuous (φ i)) :
    ContinuousOn (uncurry (bandDensity X m φ)) (Icc 0 H ×ˢ univ) := by
  have hmap : MapsTo Prod.fst (Icc (0 : ℝ) H ×ˢ (univ : Set ℝ)) (Icc 0 H) :=
    fun _ h => h.1
  unfold bandDensity uncurry
  refine continuousOn_finsetSum _ (fun i _ => ?_)
  exact ((hm i).comp continuousOn_fst hmap).mul ((hc i).comp_continuousOn
    (continuousOn_snd.sub ((hX i).comp continuousOn_fst hmap)))

theorem interaction_bound {X m φ : ι → ℝ → ℝ} {Y p ψ : κ → ℝ → ℝ}
    {M : ι → ℝ} {P : κ → ℝ} (hH : 0 ≤ H) (hg : 0 < g)
    (hX : ∀ i, ContinuousOn (X i) (Icc 0 H))
    (hY : ∀ k, ContinuousOn (Y k) (Icc 0 H))
    (hm : ∀ i, ContinuousOn (m i) (Icc 0 H))
    (hp : ∀ k, ContinuousOn (p k) (Icc 0 H))
    (hM : ∀ i, 0 ≤ M i) (hP : ∀ k, 0 ≤ P k)
    (hb : ∀ i, ∀ t ∈ Icc 0 H, m i t ≤ M i)
    (hb' : ∀ k, ∀ t ∈ Icc 0 H, p k t ∈ Icc 0 (P k))
    (hc : ∀ i, Continuous (φ i)) (hk : ∀ i, HasCompactSupport (φ i))
    (hn : ∀ i x, 0 ≤ φ i x) (hprob : ∀ i, (∫ x, φ i x) = 1)
    (hc' : ∀ k, Continuous (ψ k)) (hn' : ∀ k x, 0 ≤ ψ k x)
    (hprob' : ∀ k, (∫ x, ψ k x) = 1)
    (hgap : ∀ i k, TransverseGap H g (X i) (Y k)) :
    (∫ t in Icc 0 H, ∫ x, bandDensity X m φ t x * bandDensity Y p ψ t x) ≤
      (∑ i, M i) * ((∑ k, P k)/g) := by
  let Q := bandDensity Y p ψ
  have hQ := bandDensity_continuous hY hp hc'
  have hQn (t : ℝ) (ht : t ∈ Icc 0 H) (x : ℝ) : 0 ≤ Q t x :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hb' k t ht).1 (hn' k _)
  have htrans (i : ι) (z : ℝ) : (∫ t in Icc 0 H, Q t (X i t + z)) ≤ (∑ k, P k)/g :=
    transverse_family hH hg (hX i) hY (hgap i) hc' hn' hprob' hp hP
      (fun k t ht => (hb' k t ht).2) z
  have hall (i : ι) := interaction_one (hX i) (hm i) (hM i) (hb i)
    (hc i) (hk i) (hn i) (hprob i) hQ hQn (htrans i)
  let A := fun (i : ι) t => ∫ x, m i t * φ i (x-X i t) * Q t x
  have hEq (t : ℝ) (ht : t ∈ Icc 0 H) :
      (∫ x, bandDensity X m φ t x * bandDensity Y p ψ t x) = ∑ i, A i t := by
    have hQt : Continuous (Q t) :=
      continuous_finsetSum _ (fun k _ => continuous_const.mul
        ((hc' k).comp (continuous_id.sub continuous_const)))
    have hi (i : ι) : Integrable (fun x => m i t * φ i (x-X i t) * Q t x) := by
      refine (continuous_const.mul ((hc i).comp (continuous_id.sub continuous_const))
        |>.mul hQt).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact
        ((hk i).image (continuous_const.add continuous_id : Continuous (fun x => X i t + x))) ?_
      intro x hx
      have hx' : φ i (x-X i t) ≠ 0 := by
        intro h
        apply hx
        simp [h]
      exact ⟨x-X i t, subset_tsupport _ hx', add_sub_cancel _ _⟩
    change (∫ x, (∑ i, m i t * φ i (x-X i t)) * Q t x) = _
    simp_rw [Finset.sum_mul]
    exact integral_finsetSum _ (fun i _ => hi i)
  rw [setIntegral_congr_fun measurableSet_Icc hEq, integral_finsetSum _
    (fun i _ => (hall i).1), Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (hall i).2

/-- The second inequality of (8.2), using the trial upper bound 2 V
for the sum of mass suprema in each family separately. -/
theorem interaction_quadratic {X m φ : ι → ℝ → ℝ} {Y p ψ : κ → ℝ → ℝ}
    {M : ι → ℝ} {P : κ → ℝ} (hH : 0 ≤ H) (hg : 0 < g)
    (hX : ∀ i, ContinuousOn (X i) (Icc 0 H))
    (hY : ∀ k, ContinuousOn (Y k) (Icc 0 H))
    (hm : ∀ i, ContinuousOn (m i) (Icc 0 H))
    (hp : ∀ k, ContinuousOn (p k) (Icc 0 H))
    (hM : ∀ i, 0 ≤ M i) (hP : ∀ k, 0 ≤ P k)
    (hb : ∀ i, ∀ t ∈ Icc 0 H, m i t ≤ M i)
    (hb' : ∀ k, ∀ t ∈ Icc 0 H, p k t ∈ Icc 0 (P k))
    (hc : ∀ i, Continuous (φ i)) (hk : ∀ i, HasCompactSupport (φ i))
    (hn : ∀ i x, 0 ≤ φ i x) (hprob : ∀ i, (∫ x, φ i x) = 1)
    (hc' : ∀ k, Continuous (ψ k)) (hn' : ∀ k x, 0 ≤ ψ k x)
    (hprob' : ∀ k, (∫ x, ψ k x) = 1)
    (hgap : ∀ i k, TransverseGap H g (X i) (Y k))
    {V : ℝ} (hi : ∑ i, M i ≤ 2*V) (hj : ∑ k, P k ≤ 2*V) :
    (∫ t in Icc 0 H, ∫ x, bandDensity X m φ t x * bandDensity Y p ψ t x) ≤
      (4/g) * V^2 := by
  have hM' : 0 ≤ ∑ i, M i := Finset.sum_nonneg fun i _ => hM i
  have hP' : 0 ≤ ∑ k, P k := Finset.sum_nonneg fun k _ => hP k
  refine (interaction_bound hH hg hX hY hm hp hM hP hb hb' hc hk hn hprob
    hc' hn' hprob' hgap).trans ?_
  refine (mul_le_mul hi (div_le_div_of_nonneg_right hj hg.le)
    (div_nonneg hP' hg.le) (hM'.trans hi)).trans_eq ?_
  ring

end Glass

