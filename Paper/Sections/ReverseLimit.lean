import Paper.Sections.Travel
import Paper.Sections.ResidualLimit
import Paper.Sections.WaitBudget

open MeasureTheory Filter Metric Set
open scoped Topology
namespace Glass

variable {L T ρ C γ : ℝ} {p : State} {U : Path} {V : ℕ → Path}

theorem strip_ball (hr : 0 < ρ) (hm : StripMeasurable L T U)
    (h : ∀ t ∈ Icc 0 T, Near L p ρ (U t)) :
    ∀ᵐ z ∂volume.restrict (strip L T), U z.1 z.2 ∈ closedBall p ρ := by
  let f : ℝ × ℝ → State := fun z => U z.1 z.2
  unfold StripMeasurable at hm
  let g := hm.mk f
  have hgm : Measurable g := hm.stronglyMeasurable_mk.measurable
  have he : f =ᵐ[volume.restrict (strip L T)] g := hm.ae_eq_mk
  suffices hh : ∀ᵐ z ∂volume.restrict (strip L T), g z ∈ closedBall p ρ by
    filter_upwards [he, hh] with z hz hz'
    change f z ∈ closedBall p ρ
    rwa [hz]
  rw [Measure.volume_eq_prod, strip, ← Measure.prod_restrict] at he ⊢
  apply (Measure.ae_prod_iff_ae_ae (hgm measurableSet_closedBall)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioo, Measure.ae_ae_of_ae_prod he] with t ht ht'
  filter_upwards [ht', near_ae hr.le (h t (Ioo_subset_Icc_self ht))] with x hx hx'
  rw [← hx,mem_closedBall,dist_eq_norm]
  exact hx'

theorem trial_limit (hg : 1 < γ) (hL : 0 < L) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u})
    (hb : ∀ n, ∀ t ∈ Icc 0 T, Near L p ρ (V n t)) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hc : ∀ n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, l1 L (V n t) (V n s) ≤ C * |t-s| + a n)
    (hv : ∀ n, StripMeasurable L T (V n))
    (hw : ∀ i : Fin 3, ∀ φ : Test, IsTest L T φ →
      Tendsto (fun n => weak L T (V n) (fun u => u i) (fun u => -(flux γ u i)) φ) atTop (𝓝 0))
    (he : ∀ φ : Test, IsTest L T φ → (∀ z, 0 ≤ φ z) →
      ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ n, e n ≤ weak L T (V n) (entropy γ) (fun _ => 0) φ) :
    ∃ (W : Path) (k : ℕ → ℕ), StrictMono k ∧ Budget L T p ρ W ∧ LipBound L T C W ∧
      StripMeasurable L T W ∧ ReverseWeak γ L T W ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, l1 L (V (k n) t) (W t) < ε := by
  obtain ⟨U,k,hm,hu,hu',ht⟩ := approx_compact hL hr hb ha hc
  obtain ⟨W,hW,h⟩ := time_measurable_rep hL hu.1
  have hn (t : ℝ) (ht : t ∈ Icc 0 T) : Near L p ρ (W t) :=
    near_slice_eq (hu.2 t ht) (EventuallyEq.symm (h t ht))
  have hl : LipBound L T C W := by
    intro s hs t ht
    rw [l1_of_eq (h t ht) (h s hs)]
    exact hu' s hs t ht
  have hc' (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, l1 L (V (k n) t) (W t) < ε := by
    filter_upwards [ht ε hε] with n he t ht'
    rw [l1_of_eq (f := V (k n) t) EventuallyEq.rfl (h t ht')]
    exact he t ht'
  refine ⟨W,k,hm,⟨lip_continuous (fun t ht => (hn t ht).1) hl,hn⟩,hl,hW,?_,hc'⟩
  apply reverse_weak_of_limit (V := V ∘ k) hg (isCompact_closedBall p ρ) hk
    (fun n => hv (k n)) hW (fun n => strip_ball hr (hv (k n)) (hb (k n)))
    (strip_ball hr hW hn)
  · intro t ht
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hc' ε hε] with n hz
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (l1_nonneg _ _ _)]
    exact hz t ht
  · intro i φ hp
    exact (hw i φ hp).comp hm.tendsto_atTop
  · intro φ hp hb'
    obtain ⟨e,h₁,h₂⟩ := he φ hp hb'
    exact ⟨e ∘ k,h₁.comp hm.tendsto_atTop,fun n => h₂ (k n)⟩

end Glass
