import Paper.Sections.ArcMove
import Paper.Sections.ResetSize
import Paper.Sections.IsoReduction
import Paper.Sections.Local
import Paper.Sections.Global

open Set
namespace Glass

theorem isentropic_control : IsoControl := by
  intro γ hg K hK hk
  obtain ⟨r,M,hr,hM,reset⟩ := reset_size hg hK hk
  have hM' : 0 < M := one_pos.trans_le hM
  obtain ⟨m,C,hm,hC,move⟩ := arc_move hg M
  let c := 1/(1+4*C*M)
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 := div_le_self zero_le_one (le_add_of_nonneg_right (by positivity))
  let R := min r (min (1/M) (m/4/(C*M)))
  refine ⟨c,R,4/m,hc,by unfold R; positivity,by positivity,?_⟩
  intro p hp L ρ hL hρ hR u v _ _ hu hv he
  have hd := mul_pos hc hρ
  have hle := mul_le_of_le_one_left hρ.le hc'
  have h₀ : c*ρ ≤ r := hle.trans (hR.trans (min_le_left _ _))
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (hR.trans (min_le_right _ _))
  have h₃ : M*(c*ρ) ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hM').mp (hle.trans h₁)
  have h₄ : C * (M*(c*ρ)) ≤ m/4 := by
    rw [← mul_assoc, mul_comm]
    exact (le_div_iff₀ (mul_pos hC hM')).mp (hle.trans h₂)
  have h₅ : c*ρ + 4*(C*(M*(c*ρ))) = ρ := by
    unfold c
    field_simp
  obtain ⟨ε,q,w,S,d,q',w',d',hε,hq,hw,hS,hq',hw',hd,hd',hu',hq₁,hw₁,hv'⟩ :=
    reset p hp u v (c*ρ) hd h₀ hu hv he
  have h₆ := mul_le_mul_of_nonneg_left hd hC.le
  have h₇ := mul_le_mul_of_nonneg_left hd' hC.le
  rw [← hu'] at hu
  obtain ⟨hz,h₈⟩ := move ε q w S d hε hq hw hS (hd.trans h₃)
    (h₆.trans h₄) L ρ p hL (by linarith [mul_nonneg hC.le (abs_nonneg d)])
  rw [hq₁,hw₁] at hz h₈
  have hmid := dist_triangle (gasState γ q' w' S) (gasState γ q w S) p
  simp only [dist_eq_norm] at hmid
  have h₉ := (move (-ε) q' w' S d' (by rw [neg_sq,hε]) hq' hw' hS (hd'.trans h₃)
    (h₇.trans h₄) L ρ p hL (by linarith)).2
  rw [hu'] at h₈
  rw [hv'] at h₉
  have h := reach_trans hg h₈ h₉
  rwa [show period L m + period L m = 4/m * L by unfold period; ring] at h

theorem constant_control : ConstantControl := constant_of_iso isentropic_control

theorem local_from_termination (term : TerminationTarget) : LocalTarget :=
  local_of_termination term constant_control

theorem global_from_termination (term : TerminationTarget) : GlobalTarget :=
  global_of_termination term constant_control

/-- The third conclusion of Theorem 2.2, including zero entropy difference. -/
theorem pair_time {γ : ℝ} (hg : 1 < γ) {p : State} (hp : Physical γ p) :
    ∃ c r a A : ℝ, 0 < c ∧ 0 < r ∧ 0 < a ∧ 0 < A ∧
    ∀ L ρ : ℝ, 0 < L → 0 < ρ → ρ ≤ r →
    ∀ u v : State, Physical γ u → Physical γ v → u ≠ v →
    ‖u-p‖ ≤ c*ρ → ‖v-p‖ ≤ c*ρ →
    ((PairTimes γ L p ρ u v).Nonempty ↔ 0 ≤ entropy γ v - entropy γ u) ∧
    (0 ≤ entropy γ v - entropy γ u → ComparableMin (PairTimes γ L p ρ u v) a A
      (L*(1+(entropy γ v - entropy γ u)/ρ^3))) := by
  obtain ⟨c,r,A,hc,hr,hA,hu⟩ := constant_control γ hg {p} isCompact_singleton
    (singleton_subset_iff.mpr hp)
  obtain ⟨R,a,hR,ha,hl⟩ := lower_bounds hg hp
  obtain ⟨b,hb,hm⟩ := attained hg hp
  refine ⟨min c 1,min r (min R b),a,A,lt_min hc one_pos,lt_min hr (lt_min hR hb),ha,hA,?_⟩
  intro L ρ hL hρ h u v h₁ h₂ hne h₃ h₄
  simp only [le_min_iff] at h
  have hu' (he : 0 ≤ entropy γ v - entropy γ u) := hu p (mem_singleton _) L ρ hL hρ h.1
    u v h₁ h₂ (h₃.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hρ.le))
    (h₄.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hρ.le)) he
  refine ⟨⟨?_,fun he => ⟨_,hu' he⟩⟩,?_⟩
  · rintro ⟨t,ht⟩
    exact sub_nonneg.mpr (reach_entropy hg hL ht)
  · intro he
    have hs := (hm L ρ ρ hL hρ h.2.2 hρ h.2.2).2.2 u v hne ⟨_,hu' he⟩
    have hd := h₃.trans ((mul_le_of_le_one_left hρ.le (min_le_right _ _)).trans h.2.1)
    exact ⟨_,hs,(hl L _ ρ ρ hL hρ h.2.1 hρ h.2.1).2.2 u v h₁ hd hne hs.1,hs.2 (hu' he)⟩

end Glass
