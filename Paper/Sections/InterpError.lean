import Paper.Sections.Interpolate
import Paper.Sections.MiddleEssential

/-! §6.2. Local BV oscillation controls the error in replacing profiles
by their middle-half means. The interpolation does not increase variation. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Glass

variable {n N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Each coefficient of the interpolant is monotone from zero to one. -/
theorem middleInterp_tv (u : Fin (n+1) → E) (s : Set ℝ) :
    eVariationOn (middleInterp u) s ≤ ENNReal.ofReal (∑ i, ‖meanJumps u i‖) := by
  apply iSup_le
  rintro ⟨m, ⟨y, hy, _⟩⟩
  change ∑ j ∈ Finset.range m, edist (middleInterp u (y (j+1))) (middleInterp u (y j)) ≤ _
  let r (i : Fin n) (j : ℕ) := meanStep (gapParam i (y j))
  have hm (i : Fin n) : Monotone (r i) := by
    intro a b hab
    apply meanStep_mono
    unfold gapParam
    gcongr
    exact hy hab
  have he (j : ℕ) : ‖middleInterp u (y (j+1)) - middleInterp u (y j)‖ ≤
      ∑ i, (r i (j+1) - r i j)*‖meanJumps u i‖ := by
    rw [middleInterp,middleInterp,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    rw [← sub_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (hm i (Nat.le_succ j)))]
  have hdiff : ∑ j ∈ Finset.range m, ‖middleInterp u (y (j+1)) - middleInterp u (y j)‖ ≤
      ∑ i, ‖meanJumps u i‖ := by
    apply (Finset.sum_le_sum (fun j _ => he j)).trans
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [← Finset.sum_mul,Finset.sum_range_sub]
    have hu : r i m ≤ 1 := (meanStep_range _).2
    have hl : 0 ≤ r i 0 := (meanStep_range _).1
    exact mul_le_of_le_one_left (norm_nonneg _) ((sub_le_self _ hl).trans hu)
  have hf : ∑ j ∈ Finset.range m, edist (middleInterp u (y (j+1))) (middleInterp u (y j)) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr (fun _ _ => edist_ne_top _ _)
  rw [← ENNReal.ofReal_toReal hf,ENNReal.toReal_sum (fun _ _ => edist_ne_top _ _)]
  simp only [← dist_edist, dist_eq_norm_sub]
  exact ENNReal.ofReal_le_ofReal hdiff

variable [CompleteSpace E]

theorem middleInterp_mean (hN : 2 ≤ n+1) (u : Fin (n+1) → E) (i : Fin (n+1)) :
    midMean (n+1) i.val (middleInterp u) = u i := by
  have he : EqOn (middleInterp u) (fun _ => u i) (midCell (n+1) i.val) := by
    intro x hx
    apply middleInterp_middle u i
    unfold midCell at hx
    simpa only [Nat.cast_add, Nat.cast_one] using (Ioo_subset_Icc_self hx)
  rw [midMean,setIntegral_congr_fun (show MeasurableSet (midCell (n+1) i.val) from
    measurableSet_Ioo) he,setIntegral_const,midCell_volume hN,smul_smul,
    mul_one_div_cancel (by positivity),one_smul]

def midSamples (n : ℕ) (f : ℝ → E) (i : Fin (n+1)) := midMean (n+1) i.val f

theorem midSamples_bound (hN : 2 ≤ n+1) {f : ℝ → E} (hf : BoundedVariationOn f (Ioo 0 1)) :
    ∑ i, ‖meanJumps (midSamples n f) i‖ ≤ (eVariationOn f (Ioo 0 1)).toReal := by
  have he (i : Fin n) : ‖meanJumps (midSamples n f) i‖ = ‖midDelta (n+1) (1+i.val) f‖ := by
    simp [meanJumps,midSamples,midDelta,Nat.add_comm 1]
  simp_rw [he]
  refine Eq.trans_le ?_ (mid_variation hN hf)
  rw [Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel,← Fin.sum_univ_eq_sum_range]

theorem middleInterp_tv_le (hN : 2 ≤ n+1) {f : ℝ → E} (hf : BoundedVariationOn f (Ioo 0 1))
    (s : Set ℝ) :
    eVariationOn (middleInterp (midSamples n f)) s ≤ eVariationOn f (Ioo 0 1) :=
  (middleInterp_tv _ _).trans ((ENNReal.ofReal_le_ofReal (midSamples_bound hN hf)).trans_eq
    (ENNReal.ofReal_toReal hf))

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem bv_unit_integrable {f : ℝ → E} (hf : BoundedVariationOn f (Ioo 0 1)) :
    IntegrableOn f (Ioo 0 1) := by
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioo]
  let e : Ioo (0:ℝ) 1 → ℝ := Subtype.val
  have he : BoundedVariationOn (f ∘ e) univ :=
    ne_top_of_le_ne_top hf (eVariationOn.comp_le_of_monotoneOn f e
      (fun _ _ _ _ h => h) (fun x _ => x.property))
  have : IsFiniteMeasure (volume.comap e) := by
    unfold e
    rw [isFiniteMeasure_iff, comap_subtype_coe_apply measurableSet_Ioo,
      image_univ, Subtype.range_val, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  exact he.integrable

theorem midMean_oscillation (hN : 2 ≤ N) {i : ℕ} {K : Set ℝ}
    (hs : K ⊆ Ioo 0 1) (hm : midCell N i ⊆ K) {f : ℝ → E}
    (hf : BoundedVariationOn f (Ioo 0 1)) {x : ℝ} (hx : x ∈ K) :
    ‖f x - midMean N i f‖ ≤ (eVariationOn f K).toReal := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hv : volume (midCell N i) < ∞ := by simp [midCell]
  have he : f x - midMean N i f = (2*(N:ℝ)) • ∫ y in midCell N i, f x - f y := by
    have hi : IntegrableOn (fun _ => f x) (midCell N i) := integrableOn_const hv.ne
    rw [integral_sub hi ((bv_unit_integrable hf).mono_set (hm.trans hs)),
      smul_sub,setIntegral_const,midCell_volume hN,smul_smul,mul_one_div_cancel (by positivity),
      one_smul,midMean]
  rw [he,norm_smul,Real.norm_of_nonneg (by positivity)]
  have hb (y : ℝ) (hy : y ∈ midCell N i) : ‖f x - f y‖ ≤ (eVariationOn f K).toReal := by
    rw [← dist_eq_norm_sub]
    exact (hf.mono hs).dist_le hx (hm hy)
  refine (mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const hv hb)
    (by positivity : 0 ≤ 2*(N:ℝ))).trans_eq ?_
  rw [midCell_volume hN]
  field_simp

/-- The estimate with matching middle-half means applies in particular
to the two scalar entropies after the common additive shift. -/
theorem midMean_match_l1 (hN : 2 ≤ N) {f g : ℝ → E}
    (hf : BoundedVariationOn f (Ioo 0 1)) (hg : BoundedVariationOn g (Ioo 0 1))
    (he : ∀ j < N, midMean N j f = midMean N j g) :
    (∫ x in Ioo (0:ℝ) 1, ‖f x - g x‖) ≤
      ((eVariationOn f (Ioo 0 1)).toReal + (eVariationOn g (Ioo 0 1)).toReal) / N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let a (j : ℕ) := (j:ℝ)/N
  let K (j : ℕ) := Ioo (0:ℝ) 1 ∩ Icc (a j) (a (j+1))
  let v (u : ℝ → E) (j : ℕ) := (eVariationOn u (K j)).toReal
  have hm : StrictMono a := fun _ _ h => div_lt_div_of_pos_right (Nat.cast_lt.mpr h) hn
  have h0 : a 0 = 0 := by simp [a]
  have h1 : a N = 1 := div_self hn.ne'
  have ha (j : ℕ) : a (j+1) - a j = 1/N := by simp [a, ← sub_div]
  have hsub (j : ℕ) (hj : j < N) : Ioo (a j) (a (j+1)) ⊆ Ioo 0 1 :=
    Ioo_subset_Ioo (h0 ▸ hm.monotone (Nat.zero_le j)) (h1 ▸ hm.monotone hj)
  have hmid (j : ℕ) (hj : j < N) : midCell N j ⊆ K j := by
    intro y hy
    refine ⟨midCell_subset hN hj hy,?_,?_⟩
    · exact (div_le_div_of_nonneg_right
        (show (j:ℝ) ≤ (j:ℝ)+1/4 by linarith) hn.le).trans hy.1.le
    · exact hy.2.le.trans (div_le_div_of_nonneg_right
        (show (j:ℝ)+3/4 ≤ ((j+1:ℕ):ℝ) by push_cast; linarith) hn.le)
  have hsum (u : ℝ → E) (hu : BoundedVariationOn u (Ioo 0 1)) :
      ∑ j ∈ Finset.range N, v u j ≤ (eVariationOn u (Ioo 0 1)).toReal := by
    have hpt (j : ℕ) (hj : 0 < j) (hjn : j < N) : a j ∈ Ioo 0 1 :=
      ⟨h0 ▸ hm hj,h1 ▸ hm hjn⟩
    have hc (j : ℕ) (_ : j ∈ Finset.range N) : eVariationOn u (K j) ≠ ∞ :=
      hu.mono inter_subset_left
    unfold v
    rw [← ENNReal.toReal_sum hc]
    unfold K
    rw [eVariationOn.sum u hm.monotone hpt]
    exact ENNReal.toReal_mono hu (eVariationOn.mono _ inter_subset_left)
  let G := fun x => ‖f x - g x‖
  have hG : IntegrableOn G (Ioo 0 1) :=
    ((bv_unit_integrable hf).sub (bv_unit_integrable hg)).norm
  have hi (j : ℕ) (hj : j < N) : IntervalIntegrable G volume (a j) (a (j+1)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (hm (Nat.lt_succ_self j)).le).mpr
      (hG.mono_set (hsub j hj))
  have hcell (j : ℕ) (hj : j < N) :
      (∫ x in a j..a (j+1), G x) ≤ (1/(N:ℝ)) * (v f j + v g j) := by
    have hbound (x : ℝ) (hx : x ∈ Ioo (a j) (a (j+1))) : G x ≤ v f j + v g j := by
      have hx' : x ∈ K j := ⟨hsub j hj hx,Ioo_subset_Icc_self hx⟩
      have h₁ := midMean_oscillation hN inter_subset_left (hmid j hj) hf hx'
      have h₂ := midMean_oscillation hN inter_subset_left (hmid j hj) hg hx'
      rw [he j hj] at h₁
      rw [norm_sub_rev] at h₂
      exact (norm_sub_le_norm_sub_add_norm_sub (f x) (midMean N j g) (g x)).trans
        (add_le_add h₁ h₂)
    have ht := intervalIntegral.integral_mono_on_of_le_Ioo (hm (Nat.lt_succ_self j)).le
      (hi j hj) (intervalIntegrable_const (c := v f j + v g j)) hbound
    rwa [intervalIntegral.integral_const, ha j, smul_eq_mul] at ht
  have ht := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [h0,h1,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at ht
  change (∫ x in Ioo (0:ℝ) 1, G x) ≤ _
  rw [← ht]
  refine (Finset.sum_le_sum (fun j hj => hcell j (Finset.mem_range.mp hj))).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (add_le_add (hsum f hf) (hsum g hg)) hn.le

theorem middleInterp_l1 (hN : 2 ≤ n+1) {f : ℝ → E} (hf : BoundedVariationOn f (Ioo 0 1)) :
    (∫ x in Ioo (0:ℝ) 1, ‖middleInterp (midSamples n f) x - f x‖) ≤
      2 * (eVariationOn f (Ioo 0 1)).toReal / (n+1:ℝ) := by
  let g := middleInterp (midSamples n f)
  have htv : eVariationOn g (Ioo 0 1) ≤ eVariationOn f (Ioo 0 1) :=
    middleInterp_tv_le hN hf _
  have hg : BoundedVariationOn g (Ioo 0 1) := ne_top_of_le_ne_top hf htv
  have he (j : ℕ) (hj : j < n+1) : midMean (n+1) j g = midMean (n+1) j f :=
    middleInterp_mean hN (midSamples n f) ⟨j,hj⟩
  refine (midMean_match_l1 hN hg hf he).trans ?_
  rw [Nat.cast_add,Nat.cast_one,two_mul]
  exact div_le_div_of_nonneg_right (add_le_add (ENNReal.toReal_mono hf htv) le_rfl) (by positivity)

theorem midMean_shift (hN : 2 ≤ N) {i : ℕ} (hi : i < N) {f : ℝ → E}
    (hf : BoundedVariationOn f (Ioo 0 1)) (a : E) :
    midMean N i (fun x => f x + a) = midMean N i f + a := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hc : IntegrableOn (fun _ => a) (midCell N i) := integrableOn_const (by simp [midCell])
  rw [midMean, integral_add ((bv_unit_integrable hf).mono_set (midCell_subset hN hi)) hc,
    smul_add, setIntegral_const, midCell_volume hN, smul_smul, mul_one_div_cancel (by positivity),
    one_smul, midMean]

/-- Apply the shift given by the matched adjacent differences to the
entropy profile itself. Its variation is unchanged. -/
theorem mid_entropy_shift (hN : 2 ≤ n+1) {star out : ℝ → ℝ}
    (hs : BoundedVariationOn star (Ioo 0 1)) (ho : BoundedVariationOn out (Ioo 0 1))
    (he : adjacent (midSamples n star) = adjacent (midSamples n out)) :
    ∃ a : ℝ, (∀ j < n+1, midMean (n+1) j (fun x => star x + a) = midMean (n+1) j out) ∧
      (∀ s : Set ℝ, eVariationOn (fun x => star x + a) s = eVariationOn star s) ∧
      (∫ x in Ioo (0:ℝ) 1, |star x + a - out x|) ≤
        ((eVariationOn star (Ioo 0 1)).toReal + (eVariationOn out (Ioo 0 1)).toReal) / (n+1:ℝ) := by
  obtain ⟨a,ha⟩ := (adjacent_eq_iff (midSamples n out) (midSamples n star)).mp he.symm
  have hm (j : ℕ) (hj : j < n+1) :
      midMean (n+1) j (fun x => star x + a) = midMean (n+1) j out := by
    rw [midMean_shift hN hj hs]
    exact (ha ⟨j,hj⟩).symm
  have ht (s : Set ℝ) : eVariationOn (fun x => star x + a) s = eVariationOn star s := by
    simp only [eVariationOn,edist_eq_enorm_sub,add_sub_add_right_eq_sub]
  have h' : BoundedVariationOn (fun x => star x + a) (Ioo 0 1) := by
    rw [BoundedVariationOn, ht]
    exact hs
  exact ⟨a,hm,ht,by simpa only [Real.norm_eq_abs,ht,Nat.cast_add,Nat.cast_one] using
    (midMean_match_l1 hN h' ho hm)⟩

/-- The interpolator and its error depend only on the a.e. equivalence class.
The factor N/2 is placed on the left to avoid an infinite variation on the right
being converted to a real number. -/
theorem middleInterp_essential (hN : 2 ≤ n+1) (f : ℝ → E) :
    ENNReal.ofReal (((n+1:ℝ)/2) * ∫ x in Ioo (0:ℝ) 1,
      ‖middleInterp (midSamples n f) x - f x‖) ≤
      ⨅ g : {g : ℝ → E // f =ᵐ[dx 1] g}, eVariationOn g.val (Ioo 0 1) := by
  apply le_iInf
  rintro ⟨g,hg⟩
  change _ ≤ eVariationOn g (Ioo 0 1)
  by_cases h : BoundedVariationOn g (Ioo 0 1)
  · have he : midSamples n f = midSamples n g := by
      funext i
      unfold midSamples midMean
      rw [integral_congr_ae (ae_mono (Measure.restrict_mono
        (midCell_subset hN i.isLt) le_rfl) hg)]
    have he' : (∫ x in Ioo (0:ℝ) 1, ‖middleInterp (midSamples n f) x - f x‖) =
        ∫ x in Ioo (0:ℝ) 1, ‖middleInterp (midSamples n g) x - g x‖ := by
      rw [he]
      refine integral_congr_ae ?_
      filter_upwards [hg] with x hx
      rw [hx]
    rw [he',← ENNReal.ofReal_toReal h]
    apply ENNReal.ofReal_le_ofReal
    have he₁ := (le_div_iff₀ (by positivity : (0:ℝ) < n+1)).mp (middleInterp_l1 hN h)
    linarith only [he₁]
  · unfold BoundedVariationOn at h
    rw [not_ne_iff.mp h]
    exact le_top

end Glass
