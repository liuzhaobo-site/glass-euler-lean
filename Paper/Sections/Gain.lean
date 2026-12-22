import Paper.Sections.Entropy
import Paper.Sections.Lower

/-! Quantitative endpoint entropy obstruction for Theorem 2.2. -/
open MeasureTheory Set Filter
namespace Glass

variable {γ L T ρ : ℝ} {p q : State} {f : Profile}

theorem reach_entropy_ae (hg : 1 < γ) (h : Reach γ L T p ρ f q) :
    ∀ᵐ x ∂dx L, entropy γ (f x) ≤ entropy γ q := by
  obtain ⟨hT,_,U,hU,hB,hi,ht⟩ := h
  have hm := entropy_monotone hg hT hU hB.1 (left_mem_Icc.mpr hT.le)
    (right_mem_Icc.mpr hT.le) hT.le
  filter_upwards [hm,hi,ht] with x hx h₀ h₁
  rw [h₀,h₁] at hx
  exact hx

theorem gain_lower (hg : 1 < γ) (h : Reach γ L T p ρ f q)
    {a b d : ℝ} (ha : 0 ≤ a) (hb : b ≤ L) (hab : a ≤ b)
    (hd : ∀ x ∈ Ioo a b, d ≤ entropy γ q - entropy γ (f x)) :
    (b-a)*d ≤ ∫ x, entropy γ q - entropy γ (f x) ∂dx L := by
  have hnn := reach_entropy_ae hg h
  obtain ⟨hT,_,U,hU,hB,h₀,_⟩ := h
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  have hi : Integrable (fun x => entropy γ (f x)) (dx L) :=
    (entropy_integrable hg hU hB.1 (left_mem_Icc.mpr hT.le)).congr
      (h₀.mono fun _ hx => congrArg (entropy γ) hx)
  have hdif : Integrable (fun x => entropy γ q - entropy γ (f x)) (dx L) :=
    (integrable_const _).sub hi
  have hμ : (dx L).real (Ioo a b) = b-a := by
    rw [measureReal_def, dx, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_self_of_subset_left (Ioo_subset_Ioo ha hb), Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  calc
    _ = ∫ _ in Ioo a b, d ∂dx L := by rw [setIntegral_const,hμ,smul_eq_mul]
    _ ≤ ∫ x in Ioo a b, entropy γ q - entropy γ (f x) ∂dx L :=
      setIntegral_mono_on (integrable_const d).integrableOn hdif.integrableOn
        measurableSet_Ioo hd
    _ ≤ _ := setIntegral_le_integral hdif (hnn.mono fun _ hx => sub_nonneg.mpr hx)

theorem gain_halves {v : State} (hg : 1 < γ) (hL : 0 < L)
    (h : Reach γ L T p ρ (fun x => if x < L/2 then p else v) q) :
    entropy γ v ≤ entropy γ q ∧
    L/2 * (entropy γ v - entropy γ p) ≤
      ∫ x, entropy γ q - entropy γ (if x < L/2 then p else v) ∂dx L := by
  have hm : dx L (Ioo (L/2) L) ≠ 0 := by
    rw [dx, Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left
      (Ioo_subset_Ioo (by linarith : 0 ≤ L/2) le_rfl), Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  obtain ⟨x,hx,hv⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm
    (ae_restrict_of_ae (reach_entropy_ae hg h))
  rw [ite_eq_right (not_lt.mpr hx.1.le)] at hv
  refine ⟨hv, ?_⟩
  have hg' := gain_lower hg h (a := 0) (b := L/2) (d := entropy γ v - entropy γ p)
    le_rfl (by linarith) (by positivity) (by
      intro y hy
      rw [ite_eq_left hy.2]
      linarith)
  rwa [sub_zero] at hg'

theorem gain_constant {u : State} (hg : 1 < γ) (hL : 0 < L)
    (h : Reach γ L T p ρ (const u) q) :
    L * (entropy γ q - entropy γ u) ≤
      ∫ x, entropy γ q - entropy γ (const u x) ∂dx L := by
  simpa only [sub_zero] using gain_lower hg h (a := 0) (b := L)
    (d := entropy γ q - entropy γ u) le_rfl le_rfl hL.le (fun _ _ => le_rfl)

theorem gain_from_free (hg : 1 < γ) (hp : Physical γ p) :
    ∃ d s : ℝ, 0 < d ∧ 0 < s ∧ ∀ L T ρ δ : ℝ, 0 < L → 0 < δ → δ ≤ d →
      T ∈ FreeTimes γ L p ρ δ → ∃ f q, Reach γ L T p ρ f q ∧
        s * L * δ ≤ ∫ x, entropy γ q - entropy γ (f x) ∂dx L := by
  obtain ⟨c,d,hc,hd,pick⟩ := half_datum hg hp
  refine ⟨d,c/2,hd,by positivity,?_⟩
  intro L T ρ δ hL hδ hδd hfree
  obtain ⟨v,_,_,he,_,_,hf⟩ := pick L δ hL hδ hδd
  obtain ⟨q,hq⟩ := hfree.2 _ hf
  refine ⟨_,q,hq,le_trans (le_of_eq ?_) (gain_halves hg hL hq).2⟩
  rw [he]
  ring

/-- The only remaining analytic estimate in this reduction is the
integrated entropy production bound, with constants independent of L and T. -/
def TotalGainBound (γ : ℝ) (p : State) (r C : ℝ) : Prop :=
  ∀ L T ρ : ℝ, 0 < L → 0 < T → 0 < ρ → ρ ≤ r →
    ∀ U, Admissible γ L T U → Budget L T p ρ U →
    (∫ x, entropy γ (U T x) - entropy γ (U 0 x) ∂dx L) ≤ C*T*ρ^3

theorem gain_of_total {r C : ℝ} (bound : TotalGainBound γ p r C)
    (hL : 0 < L) (hρ : 0 < ρ) (hr : ρ ≤ r) (h : Reach γ L T p ρ f q) :
    (∫ x, entropy γ q - entropy γ (f x) ∂dx L) ≤ C*T*ρ^3 := by
  obtain ⟨hT,_,U,hU,hB,h₀,h₁⟩ := h
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (bound L T ρ hL hT hρ hr U hU hB)
  filter_upwards [h₀,h₁] with x hx hy
  rw [hx,hy]
  rfl

private theorem combine_gain {k s C D : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (hC : 0 < C) (hD : 0 ≤ D) (ht : k*L ≤ T) (hd : s*L*D ≤ C*T*ρ^3) :
    min k (s/C) / 2 * (L*(1+D/ρ^3)) ≤ T := by
  have h₁ := (mul_le_mul_of_nonneg_right (min_le_left k (s/C)) hL.le).trans ht
  have h₂ : s/C * (L*(D/ρ^3)) ≤ T := by
    field_simp
    linarith
  have h₃ := (mul_le_mul_of_nonneg_right (min_le_right k (s/C))
    (show 0 ≤ L*(D/ρ^3) by positivity)).trans h₂
  linarith

theorem lower_of_total {r C : ℝ} (hg : 1 < γ) (hp : Physical γ p)
    (hr : 0 < r) (hC : 0 < C) (bound : TotalGainBound γ p r C) :
    ∃ R a : ℝ, 0 < R ∧ 0 < a ∧
    ∀ L T ρ δ : ℝ, 0 < L → 0 < ρ → ρ ≤ R → 0 < δ → δ ≤ R →
    (T ∈ FreeTimes γ L p ρ δ → a * (L * (1 + δ/ρ^3)) ≤ T) ∧
    (∀ q, p ≠ q → T ∈ FixedTimes γ L p ρ δ q →
      a * (L * (1 + (entropy γ q - entropy γ p)/ρ^3)) ≤ T) ∧
    (∀ u v, Physical γ u → ‖u-p‖ ≤ R → u ≠ v → T ∈ PairTimes γ L p ρ u v →
      a * (L * (1 + (entropy γ v - entropy γ u)/ρ^3)) ≤ T) := by
  obtain ⟨d,s,hd,hs,free⟩ := gain_from_free hg hp
  obtain ⟨r₁,k₁,hr₁,hk₁,hf⟩ := travel_free hg hp
  obtain ⟨r₂,k₂,hr₂,hk₂,hu⟩ := travel_pair hg hp
  let R := min (min r d) (min r₁ r₂)
  let k := min k₁ k₂
  let z := min s 1
  have hR : 0 < R := by unfold R; positivity
  have hk : 0 < k := lt_min hk₁ hk₂
  have hz : 0 < z := lt_min hs one_pos
  refine ⟨R, min k (z/C) / 2,hR, by positivity, ?_⟩
  intro L T ρ δ hL hρ hρR hδ hδR
  have hρr := (le_min_iff.mp (le_min_iff.mp hρR).1).1
  have hρ' := le_min_iff.mp (le_min_iff.mp hρR).2
  have hδ' := (le_min_iff.mp (le_min_iff.mp hδR).2).1
  have hδd := (le_min_iff.mp (le_min_iff.mp hδR).1).2
  have pair (u v : State) (h : Physical γ u) (hur : ‖u-p‖ ≤ R) (hne : u ≠ v)
      (hq : T ∈ PairTimes γ L p ρ u v) :
      min k (z/C) / 2 * (L * (1 + (entropy γ v - entropy γ u)/ρ^3)) ≤ T := by
    have h₂ := (le_min_iff.mp (le_min_iff.mp hur).2).2
    obtain ⟨ht,he⟩ := hu L T ρ hL hρ.le hρ'.2 u v h h₂ hne hq
    apply combine_gain hL hρ hC (sub_nonneg.mpr he)
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hL.le).trans ht)
    have hh := (gain_constant hg hL hq).trans (gain_of_total bound hL hρ hρr hq)
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg hL.le (sub_nonneg.mpr he))
      (min_le_right s 1)).trans hh
  refine ⟨?_,?_,pair⟩
  · intro ht
    obtain ⟨f,q,hq,hg'⟩ := free L T ρ δ hL hδ hδd ht
    apply combine_gain hL hρ hC hδ.le
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) hL.le).trans
        (hf L T ρ δ hL hρ.le hρ'.1 hδ hδ' ht))
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left s 1) hL.le) hδ.le).trans
        (hg'.trans (gain_of_total bound hL hρ hρr hq))
  · intro q hne ht
    apply pair p q hp (by simpa using hR.le) hne
    apply ht.2
    change Near L p δ (fun _ => p)
    simpa only [ite_self] using twoPiece_near (p := p) (v := p) hL hδ
      (by rw [sub_self, norm_zero]; positivity)

end Glass

