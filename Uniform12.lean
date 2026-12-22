import PaperLower12
import Paper.Sections.Control
import Paper.Sections.Stop
import Paper.Sections.EntropySegment

open Set Filter MeasureTheory Metric
open scoped Topology
namespace Glass

theorem reach_units {γ L T ρ a b z D : ℝ} {p q : State} {f : Profile}
    (hg : 1 < γ) (ha : 0 < a) (hb : 0 < b) (hD : 0 < D) (hr : 0 < ρ)
    (hl : ∀ x y, dist (unitMap a b z x) (unitMap a b z y) ≤ D * dist x y)
    (h : Reach γ L T p ρ f q) :
    Reach γ L (unitTime a b*T) (unitMap a b z p) (D*ρ)
      (unitMap a b z ∘ f) (unitMap a b z q) := by
  obtain ⟨ht,hq,U,hu,hB,hi,hf⟩ := h
  have hd : 0 < unitTime a b := Real.sqrt_pos.mpr (div_pos ha hb)
  refine ⟨mul_pos hd ht,(unit_physical ha hb γ z q).mpr hq,_,unit_admissible hg ha hb z hu,
    unit_budget ha hb hD hl hr hB,?_,?_⟩
  · unfold SliceEq unitPath
    rw [zero_div]
    exact EventuallyEq.fun_comp hi (unitMap a b z)
  · unfold SliceEq unitPath
    rw [mul_div_cancel_left₀ _ hd.ne']
    exact EventuallyEq.fun_comp hf (unitMap a b z)

private theorem scale_lower12 {D k L ρ x y T d : ℝ} (hD : 1 ≤ D) (hk : 0 < k)
    (hL : 0 < L) (hr : 0 < ρ) (hx : 0 ≤ x) (hy : x/D ≤ y)
    (ht : 0 < T) (hd : d ≤ D) (h : k*(L*(1+y/(D*ρ)^3)) ≤ d*T) :
    k/D^5*(L*(1+x/ρ^3)) ≤ T := by
  have hD' := one_pos.trans_le hD
  apply le_of_mul_le_mul_left _ hD'
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right hd ht.le))
  have he : 1 / D^4 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hD)
  calc
    _ = k*(L*(1/D^4 + (x/D)/(D*ρ)^3)) := by field_simp
    _ ≤ _ := by gcongr

set_option maxHeartbeats 800000 in
theorem lower_uniform12 {γ : ℝ} (hg : 1 < γ) {K : Set State} (hK : IsCompact K)
    (hk : K ⊆ {p | Physical γ p}) :
    ∃ R a : ℝ, 0 < R ∧ 0 < a ∧ ∀ p ∈ K,
    ∀ L T ρ δ : ℝ, 0 < L → 0 < ρ → ρ ≤ R → 0 < δ → δ ≤ R →
    (T ∈ FreeTimes γ L p ρ δ → a * (L * (1 + δ/ρ^3)) ≤ T) ∧
    (∀ q, p ≠ q → T ∈ FixedTimes γ L p ρ δ q →
      a * (L * (1 + (entropy γ q - entropy γ p)/ρ^3)) ≤ T) ∧
    (∀ u v, Physical γ u → ‖u-p‖ ≤ R → u ≠ v → T ∈ PairTimes γ L p ρ u v →
      a * (L * (1 + (entropy γ v - entropy γ u)/ρ^3)) ≤ T) := by
  have href : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨r,k,hr,hk',lo⟩ := paper_lower_bounds hg href
  obtain ⟨C,hC,H⟩ := normalize_uniform hg hK (fun _ h => hk h)
  let D := max C 1
  have hD : 1 ≤ D := le_max_right _ _
  have hd := one_pos.trans_le hD
  have hc : C ≤ D := le_max_left _ _
  refine ⟨r/D,k/D^5,by positivity,by positivity,?_⟩
  intro p hp L T ρ δ hL hρ hρr hδ hδr
  have hphys : Physical γ p := hk hp
  let a := γ/p 0
  let b := (pressure γ p)⁻¹
  let z := unitShift γ p
  let F := unitMap a b z
  let G := unitMap a⁻¹ b⁻¹ (-z/Real.sqrt (a*b))
  have ha : 0 < a := div_pos (one_pos.trans hg) hphys.1
  have hb : 0 < b := inv_pos.mpr hphys.2
  have he : F p = reference γ := normalized_eq hg hphys
  have hf (x y) : dist (F x) (F y) ≤ D * dist x y :=
    ((H p hp).2.2 x y).1.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)
  have hi (x y) : dist (G x) (G y) ≤ D * dist x y := by
    have h : dist (G x) (G y) ≤ C * dist (F (G x)) (F (G y)) := ((H p hp).2.2 _ _).2
    simp only [F,G,unit_right_inverse ha hb] at h
    exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)
  have htime : unitTime a b ≤ D := (H p hp).2.1.trans hc
  have hdρ : D*ρ ≤ r := by rw [mul_comm]; exact (le_div_iff₀ hd).mp hρr
  have hδ' := div_le_self hδ.le hD
  have low := lo L (unitTime a b*T) (D*ρ) (δ/D) hL (by positivity) hdρ
    (by positivity) (hδ'.trans (hδr.trans (div_le_self hr.le hD)))
  rw [← he] at low
  have pair (u v : State) (hu : Physical γ u) (hur : ‖u-p‖ ≤ r/D) (hne : u ≠ v)
      (ht : T ∈ PairTimes γ L p ρ u v) :
      k/D^5 * (L*(1+(entropy γ v - entropy γ u)/ρ^3)) ≤ T := by
    have hv := ht.2.1
    have hu' : ‖F u-F p‖ ≤ r := by
      rw [← dist_eq_norm]
      apply (hf u p).trans
      rw [dist_eq_norm,mul_comm]
      exact (le_div_iff₀ hd).mp hur
    have hne' : F u ≠ F v := by
      intro e
      have h := congrArg G e
      simp only [F,G,unit_inverse ha hb] at h
      exact hne h
    have h := low.2.2 (F u) (F v) ((unit_physical ha hb γ z u).mpr hu) hu' hne'
      (reach_units hg ha hb hd hρ hf ht)
    simp only [F,unit_entropy ha hb hu,unit_entropy ha hb hv,add_sub_add_right_eq_sub] at h
    have hpos := sub_nonneg.mpr (reach_entropy hg hL ht)
    exact scale_lower12 hD hk' hL hρ hpos (div_le_self hpos hD) ht.1 htime h
  refine ⟨?_,?_,pair⟩
  · intro ht
    apply scale_lower12 hD hk' hL hρ hδ.le (le_refl (δ/D)) ht.1 htime
    apply low.1
    refine ⟨mul_pos (Real.sqrt_pos.mpr (div_pos ha hb)) ht.1,?_⟩
    intro f hnear
    have h := lip_near hd hi (div_pos hδ hd) hnear
    have hgf : G (F p) = p := unit_inverse ha hb z p
    rw [hgf,mul_div_cancel₀ _ hd.ne'] at h
    obtain ⟨q,hq⟩ := ht.2 _ h
    refine ⟨F q,?_⟩
    have e : F ∘ (G ∘ f) = f := funext fun x => unit_right_inverse ha hb z (f x)
    have hq' := reach_units hg ha hb hd hρ hf hq
    rwa [e] at hq'
  · intro q hn ht
    exact pair p q hphys (by simpa using (div_pos hr hd).le) hn
      (ht.2 (const p) (near_const hδ.le p))

end Glass

