import CompactLiu12
import Paper.Sections.Persistence
import Paper.Sections.PhysicalCriterion

open Set MeasureTheory Metric Glass Glass.JumpSign12 Glass.EntropyLocal12
noncomputable section
namespace Recheck21

-- Current Lemma 2.1, TeX 209–234. The speed, measure and integral
-- constants are chosen before the datum, L, T and the cone.
theorem local_entropy {γ : ℝ} (hg : 1 < γ) {K : Set State}
    (hc : IsCompact K) (hk : K ⊆ {u | Physical γ u}) :
    ∃ ε C D V : ℝ, 0 < ε ∧ 0 < C ∧ 0 < D ∧ 0 < V ∧ ∀ p ∈ K,
    ∀ L T ρ : ℝ, 0 < L → 0 < T → 0 < ρ → ρ ≤ ε →
    ∀ U, Budget L T p ρ U → StripMeasurable L T U → Conservation γ L T U →
      TimeLip L T U ∧
      (Admissible γ L T U ↔ ∀ φ : Test, IsTest L T φ → (∀ z, 0 ≤ φ z) →
          weak L T U (entropy γ) (fun _ => 0) φ ≤ 0) ∧
      (Admissible γ L T U → MovingLiu γ L T U ∧ LaxAE γ L T U ∧
        Sharp310 γ L T ρ C D U ∧
        ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ L → ∀ u : State,
        (∀ᵐ x ∂dx L, x ∈ Ioo a b → U 0 x = u) →
        ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, x ∈ Ioo (a+V*t) (b-V*t) → U t x = u) := by
  obtain ⟨r,C,D,hr,hC,hD,crit⟩ := compact_admissibility hg hc hk
  obtain ⟨s,hs,phys⟩ := hc.exists_cthickening_subset_open (physical_open hg) hk
  obtain ⟨V,hV,flux⟩ := relativeFlux_bound hg hc.cthickening phys
  refine ⟨min r s,C,D,V,lt_min hr hs,hC,hD,hV,?_⟩
  intro p hp L T ρ hL hT hρ hε U hb hm hw
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hε
  obtain ⟨lip,liu,lax,gain⟩ := crit p hp L T ρ hL hT hρ h₁ U hb hm hw
  have hball := (closedBall_subset_closedBall h₂ (x := p)).trans (closedBall_subset_cthickening hp s)
  have near (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∀ᵐ x ∂dx L, U t x ∈ cthickening s K := by
    filter_upwards [near_ae hρ.le (hb.2 t ht)] with x hx
    exact hball (by rwa [mem_closedBall,dist_eq_norm])
  refine ⟨lip,⟨?_,fun he => admissible_of_physical_weak hg hL hT hρ
    (hball.trans phys) hb hm ⟨hw,he⟩⟩,?_⟩
  · intro ha φ ht hn
    have h := ha.2.2.2 _ _ (neg_entropy_pair hg) φ ht hn
    simpa only [weak,zero_mul,add_zero,neg_mul,integral_neg,neg_nonneg] using h
  intro ha
  refine ⟨liu.mp ha,lax.mp ha,gain (liu.mp ha),?_⟩
  intro a b ha₀ hab hbL u hi t ht
  have hex : (dx L) (Ioo a b) ≠ 0 := by
    rw [dx,Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr (Ioo_subset_Ioo ha₀ hbL),
      Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have hu : u ∈ cthickening s K := by
    by_contra hn
    apply hex
    have hnone : ∀ᵐ x ∂dx L, x ∉ Ioo a b := by
      filter_upwards [hi,near 0 (left_mem_Icc.mpr hT.le)] with x he hx
      exact fun h => hn ((he h) ▸ hx)
    simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp hnone
  exact conePersistence hg hT ha hb.1 (phys hu) ha₀ hbL hV
    (fun t h => (near t h).mono fun x hx => flux u hu _ hx) hi ht
end Recheck21
