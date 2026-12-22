import Uniform12
open Set Filter MeasureTheory Metric
open scoped Topology
namespace Glass



/-- Compactness and closedness on each finite strip. The limit is a jointly
measurable representative without any loss in the slice-wise budget. -/
theorem compact_paths12 {γ : ℝ} (hg : 1 < γ) {K : Set State} (hK : IsCompact K) (hk : K ⊆ {p | Physical γ p}) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ K, ∀ L ρ : ℝ, 0 < L → 0 < ρ → ρ ≤ r →
      PathCompact γ L p ρ ∧ ReachClosed γ L p ρ := by
  refine hK.induction_on ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,fun _ h => False.elim h⟩
  · rintro s t hst ⟨r,hr,h⟩
    exact ⟨r,hr,fun p hp => h p (hst hp)⟩
  · rintro s t ⟨a,ha,h⟩ ⟨b,hb,h'⟩
    refine ⟨min a b,lt_min ha hb,?_⟩
    intro p hp L ρ hL hρ hρr
    rcases hp with hs | ht
    · exact h p hs L ρ hL hρ (le_min_iff.mp hρr).1
    · exact h' p ht L ρ hL hρ (le_min_iff.mp hρr).2
  intro q hq

  obtain ⟨a,C,ha,_,hl⟩ := time_lip hg (hk hq)
  obtain ⟨b,hb,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((physical_open hg).mem_nhds (show q ∈ {u | Physical γ u} from hk hq))
  let r := min a b / 2
  have hr' : 0 < r := by unfold r; positivity
  refine ⟨ball q r,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr'),r,hr',?_⟩
  intro p hp L ρ hL hr hρ
  rw [mem_ball] at hp
  have hsum : ρ + dist p q ≤ min a b := by unfold r at hp hρ; linarith
  have hk' : closedBall p ρ ⊆ {u | Physical γ u} := by
    intro x hx
    apply hball
    exact (dist_triangle x p q).trans ((add_le_add (mem_closedBall.mp hx) (le_refl (dist p q))).trans
      (hsum.trans (min_le_right _ _)))
  suffices hc : PathCompact γ L p ρ from ⟨hc,closed_of_compact hg hL hr hk' hc⟩
  intro T hT V hv hB
  have hc (n : ℕ) : LipBound L T (C * a) (V n) := by
    apply hl L T a hL hT ha le_rfl _ (hv n)
    apply budget_mono (r := ρ + ‖p-q‖) ⟨(hB n).1,fun t ht => near_recenter hr.le ((hB n).2 t ht) q⟩
    rw [← dist_eq_norm]
    exact hsum.trans (min_le_left _ _)
  obtain ⟨U,k,hm,hu,hu',ht⟩ := budget_compact hL hr hB hc
  have hval {W : Path} (h : Budget L T p ρ W) (t : ℝ) (h' : t ∈ Icc 0 T) :
      ∀ᵐ x ∂dx L, W t x ∈ closedBall p ρ := by
    filter_upwards [near_ae hr.le (h.2 t h')] with x hx
    rwa [mem_closedBall,dist_eq_norm]
  have hlim (t : ℝ) (h : t ∈ Icc 0 T) :
      Tendsto (fun n => l1 L (V (k n) t) (U t)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [ht ε he] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (l1_nonneg _ _ _)]
    exact hn t h
  obtain ⟨W,hw,he⟩ := admissible_closed hg hL hT (isCompact_closedBall p ρ) hk'
    (V := V ∘ k) (fun n => hv (k n)) (fun n => hval (hB (k n))) (fun n => (hB (k n)).1)
    (hval hu) hu.1 hlim
  have hn (t : ℝ) (h : t ∈ Icc 0 T) : Near L p ρ (W t) :=
    near_slice_eq (hu.2 t h) (EventuallyEq.symm (he t h))
  have hw' : LipBound L T (C * a) W := by
    intro s hs t ht
    rw [l1_of_eq (he t ht) (he s hs)]
    exact hu' s hs t ht
  refine ⟨W,k,hm,hw,⟨lip_continuous (fun t h => (hn t h).1) hw',hn⟩,?_⟩
  intro ε hε
  filter_upwards [ht ε hε] with n hn t h
  rw [l1_of_eq (f' := V (k n) t) EventuallyEq.rfl (he t h)]
  exact hn t h

private theorem positive_time_inf12 {s : Set ℝ} (hs : s.Nonempty)
    {b : ℝ} (hb : 0 < b) (hl : ∀ t ∈ s, b ≤ t) :
    0 < sInf s ∧ sInf s ∈ lowerBounds s :=
  ⟨hb.trans_le (le_csInf hs hl), fun _ ht => csInf_le ⟨b,fun _ h => hl _ h⟩ ht⟩

theorem attained12 {γ : ℝ} (hg : 1 < γ) {K : Set State} (hK : IsCompact K) (hk : K ⊆ {p | Physical γ p}) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ K, ∀ L ρ δ : ℝ, 0 < L → 0 < ρ → ρ ≤ r → 0 < δ → δ ≤ r →
      ((FreeTimes γ L p ρ δ).Nonempty →
        IsLeast (FreeTimes γ L p ρ δ) (sInf (FreeTimes γ L p ρ δ))) ∧
      (∀ q, (FixedTimes γ L p ρ δ q).Nonempty →
        IsLeast (FixedTimes γ L p ρ δ q) (sInf (FixedTimes γ L p ρ δ q))) ∧
      (∀ u v, u ≠ v → (PairTimes γ L p ρ u v).Nonempty →
        IsLeast (PairTimes γ L p ρ u v) (sInf (PairTimes γ L p ρ u v))) := by
  obtain ⟨r,k,hr,hk',hlo⟩ := lower_uniform12 hg hK hk
  obtain ⟨r',hr',hcompact⟩ := compact_paths12 hg hK hk
  refine ⟨min r r',lt_min hr hr',?_⟩
  intro p hp L ρ δ hL hρ hρr hδ hδr
  have hρ' := (le_min_iff.mp hρr).1
  have hc := (hcompact p hp L ρ hL hρ (le_min_iff.mp hρr).2).2
  have low (t : ℝ) := hlo p hp L t ρ δ hL hρ hρ' hδ (le_min_iff.mp hδr).1
  have hmin (t : ℝ) (ht : t ∈ FreeTimes γ L p ρ δ) : k * L ≤ t := by
    refine le_trans ?_ ((low t).1 ht)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hL.le
      (le_add_of_nonneg_right (by positivity))) hk'.le
  refine ⟨?_,?_,?_⟩
  · intro hn
    obtain ⟨hpos,hle⟩ := positive_time_inf12 hn (mul_pos hk' hL) hmin
    refine ⟨⟨hpos,fun f hf => ?_⟩,hle⟩
    obtain ⟨q,_,hq⟩ := hc.at_inf hg hL hn hpos (f := f) isClosed_univ (by
      intro t ht
      obtain ⟨q,hq⟩ := ht.2 f hf
      exact ⟨q,mem_univ _,hq⟩)
    exact ⟨q,hq⟩
  · intro q hn
    have hsub : FixedTimes γ L p ρ δ q ⊆ FreeTimes γ L p ρ δ :=
      fun _ ht => ⟨ht.1,fun f hf => ⟨q,ht.2 f hf⟩⟩
    obtain ⟨hpos,hle⟩ := positive_time_inf12 hn (mul_pos hk' hL) (fun t ht => hmin t (hsub ht))
    refine ⟨⟨hpos,fun f hf => ?_⟩,hle⟩
    obtain ⟨q',he,hq⟩ := hc.at_inf hg hL hn hpos (f := f) (A := {q}) isClosed_singleton
      (fun _ ht => ⟨q,rfl,ht.2 f hf⟩)
    exact (mem_singleton_iff.mp he) ▸ hq
  · intro u v hne hn
    obtain ⟨hu,hur⟩ := pair_initial_bound hL hρ.le hn
    obtain ⟨hpos,hle⟩ := positive_time_inf12 hn (mul_pos hk' hL) (fun t ht => by
      have he := sub_nonneg.mpr (reach_entropy hg hL ht)
      refine le_trans ?_ ((low t).2.2 u v hu (hur.trans hρ') hne ht)
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hL.le
        (le_add_of_nonneg_right (div_nonneg he (by positivity)))) hk'.le)
    obtain ⟨v',he,hv⟩ := hc.at_inf hg hL hn hpos (f := const u) (A := {v})
      isClosed_singleton (fun _ ht => ⟨v,rfl,ht⟩)
    refine ⟨?_,hle⟩
    change Reach γ L _ p ρ (const u) v
    exact (mem_singleton_iff.mp he) ▸ hv

theorem pair_time12 {γ : ℝ} (hg : 1 < γ) {K : Set State} (hK : IsCompact K) (hk : K ⊆ {p | Physical γ p}) :
    ∃ c r a A : ℝ, 0 < c ∧ 0 < r ∧ 0 < a ∧ 0 < A ∧
    ∀ p ∈ K, ∀ L ρ : ℝ, 0 < L → 0 < ρ → ρ ≤ r →
    ∀ u v : State, Physical γ u → Physical γ v → u ≠ v →
    ‖u-p‖ ≤ c*ρ → ‖v-p‖ ≤ c*ρ →
    ((PairTimes γ L p ρ u v).Nonempty ↔ 0 ≤ entropy γ v - entropy γ u) ∧
    (0 ≤ entropy γ v - entropy γ u → ComparableMin (PairTimes γ L p ρ u v) a A
      (L*(1+(entropy γ v - entropy γ u)/ρ^3))) := by
  obtain ⟨c,r,A,hc,hr,hA,hu⟩ := constant_control γ hg K hK hk
  obtain ⟨R,a,hR,ha,hl⟩ := lower_uniform12 hg hK hk
  obtain ⟨b,hb,hm⟩ := attained12 hg hK hk
  refine ⟨min c 1,min r (min R b),a,A,lt_min hc one_pos,lt_min hr (lt_min hR hb),ha,hA,?_⟩
  intro p hp L ρ hL hρ h u v h₁ h₂ hne h₃ h₄
  simp only [le_min_iff] at h
  have hu' (he : 0 ≤ entropy γ v - entropy γ u) := hu p hp L ρ hL hρ h.1
    u v h₁ h₂ (h₃.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hρ.le))
    (h₄.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hρ.le)) he
  refine ⟨⟨?_,fun he => ⟨_,hu' he⟩⟩,?_⟩
  · rintro ⟨t,ht⟩
    exact sub_nonneg.mpr (reach_entropy hg hL ht)
  · intro he
    have hs := (hm p hp L ρ ρ hL hρ h.2.2 hρ h.2.2).2.2 u v hne ⟨_,hu' he⟩
    have hd := h₃.trans ((mul_le_of_le_one_left hρ.le (min_le_right _ _)).trans h.2.1)
    exact ⟨_,hs,(hl p hp L _ ρ ρ hL hρ h.2.1 hρ h.2.1).2.2 u v h₁ hd hne hs.1,hs.2 (hu' he)⟩

end Glass

