import Paper.Sections.Attain
import Paper.Sections.Fixed

/-! Assemble all four conclusions of Theorem 2.2 using the same constants.
The two constructive input statements concern exact termination and
transfers between constant physical states. -/

open Set
namespace Glass

private theorem comparable_of_time {s : Set ℝ} {a A b R : ℝ}
    (hmin : s.Nonempty → IsLeast s (sInf s))
    (hlo : ∀ t ∈ s, a*R ≤ t) (hup : b*R ∈ s) (hb : b ≤ A) (hR : 0 ≤ R) :
    ComparableMin s a A R := by
  have hm := hmin ⟨_,hup⟩
  exact ⟨sInf s,hm,hlo _ hm.1,(hm.2 hup).trans (mul_le_mul_of_nonneg_right hb hR)⟩

theorem local_of_termination (term : TerminationTarget) (reset : ConstantControl) :
    LocalTarget := by
  intro γ hg p hp
  have hK : ({p} : Set State) ⊆ {u | Physical γ u} := singleton_subset_iff.mpr hp
  obtain ⟨c₁,r₁,A₁,hc₁,hr₁,hA₁,hfree⟩ := free_upper_of_termination term hg hp
  obtain ⟨c₂,r₂,C,A₂,hc₂,hr₂,hC,hA₂,hfixed⟩ :=
    fixed_of_termination term reset γ hg {p} isCompact_singleton hK
  obtain ⟨c₃,r₃,A₃,hc₃,hr₃,hA₃,hpair⟩ := reset γ hg {p} isCompact_singleton hK
  obtain ⟨r₄,a,hr₄,ha,hlo⟩ := lower_bounds hg hp
  obtain ⟨r₅,hr₅,hatt⟩ := attained hg hp
  let c := min (min c₁ c₂) (min c₃ 1)
  let r := min (min r₁ r₂) (min r₃ (min r₄ r₅))
  let A := max (max A₁ A₂) A₃
  have hc : 0 < c := lt_min (lt_min hc₁ hc₂) (lt_min hc₃ one_pos)
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (lt_min hr₃ (lt_min hr₄ hr₅))
  have hA : 0 < A := hA₃.trans_le (le_max_right _ _)
  refine ⟨c,r,C,a,A,hc,hr,hC,ha,hA,?_⟩
  intro L ρ δ hL hρ hρr hδ hδc
  have hc' : (c ≤ c₁ ∧ c ≤ c₂) ∧ c ≤ c₃ ∧ c ≤ 1 := by
    simp only [← le_min_iff]
    exact le_rfl
  have hr' : (ρ ≤ r₁ ∧ ρ ≤ r₂) ∧ ρ ≤ r₃ ∧ ρ ≤ r₄ ∧ ρ ≤ r₅ := by
    simp only [← le_min_iff]
    exact hρr
  have hA' : (A₁ ≤ A ∧ A₂ ≤ A) ∧ A₃ ≤ A := by
    simp only [← max_le_iff]
    exact le_rfl
  have hcρ := mul_le_of_le_one_left hρ.le hc'.2.2
  have hδρ := hδc.trans hcρ
  have lower (t : ℝ) := hlo L t ρ δ hL hρ hr'.2.2.1 hδ (hδρ.trans hr'.2.2.1)
  obtain ⟨hmin₁,hmin₂,hmin₃⟩ :=
    hatt L ρ δ hL hρ hr'.2.2.2 hδ (hδρ.trans hr'.2.2.2)
  refine ⟨?_,?_,?_,noUniversalTarget hg hL hp hδ⟩
  · have ht := hfree L ρ δ hL hρ hr'.1.1 hδ
      (hδc.trans (mul_le_mul_of_nonneg_right hc'.1.1 hρ.le))
    exact comparable_of_time hmin₁ (fun t => (lower t).1) ht hA'.1.1 (by positivity)
  · intro q hq hqp hgap
    have hΔ := (mul_pos hC hδ).trans_le hgap
    have hne : p ≠ q := by
      rintro rfl
      exact (lt_irrefl _) (sub_pos.mp hΔ)
    have hsmall := mul_le_mul_of_nonneg_right hc'.1.2 hρ.le
    have ht := hfixed p (mem_singleton _) L ρ δ hL hρ hr'.1.2 hδ (hδc.trans hsmall)
      q hq (hqp.trans hsmall) hgap
    exact comparable_of_time (hmin₂ q) (fun t => (lower t).2.1 q hne)
      ht hA'.1.2 (by positivity)
  · intro u v hu hv hne hup hvp
    have hsmall := mul_le_mul_of_nonneg_right hc'.2.1 hρ.le
    have hup' := (hup.trans hcρ).trans hr'.2.2.1
    have ht (h : 0 ≤ entropy γ v - entropy γ u) :
        A₃*(L*(1+(entropy γ v - entropy γ u)/ρ^3)) ∈ PairTimes γ L p ρ u v :=
      hpair p (mem_singleton _) L ρ hL hρ hr'.2.1 u v hu hv
        (hup.trans hsmall) (hvp.trans hsmall) h
    refine ⟨⟨?_, fun h => ⟨_,ht h⟩⟩, ?_⟩
    · rintro ⟨t,ht'⟩
      exact sub_nonneg.mpr (reach_entropy hg hL ht')
    · intro h
      exact comparable_of_time (hmin₃ u v hne) (fun t => (lower t).2.2 u v hu hup' hne)
        (ht h) hA'.2 (by positivity)

end Glass
