import Paper.Sections.Classification
import Paper.Sections.WeakOrder
import Paper.Sections.OrderedWeak
import Paper.Sections.ClassifiedWeak

open scoped Topology
open Set Metric MeasureTheory Filter
namespace Glass
variable {γ L T ρ : ℝ} {p : State} {U : Path}

/-- A criterion in physical time. No dissipation assumption for other
entropy pairs and no decomposition of the distributional derivative. -/
theorem admissible_of_physical_weak (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Budget L T p ρ U)
    (hm : StripMeasurable L T U) (hw : PhysicalWeak γ L T U) :
    Admissible γ L T U := by
  refine ⟨hm,⟨closedBall p ρ,isCompact_closedBall p ρ,hk,?_⟩,hw.1,?_⟩
  · intro t ht
    filter_upwards [near_ae hr.le (hb.2 t ht)] with x hx
    rwa [mem_closedBall,dist_eq_norm]
  intro E Q hq φ hp hn
  obtain ⟨A,B,C,D,g,hg',ho,hE,hQ⟩ := classify_entropy hg hq
  have hv := strip_ball hr hm hb.2
  rw [classified_weak hg hL hT hk hm hv hw A B C D g hg'.continuous hE hQ hp]
  let f := fun t x => g (entropy γ (U t x))
  have hi : IntegrableOn (Function.uncurry f) (strip L T) :=
    bounded_state_integral hm hv (hg'.continuous.measurable.comp (entropy_measurable γ))
      (hg'.continuous.comp_continuousOn ((entropy_smooth hg).continuousOn.mono hk))
  apply ordered_weak hT f hi _ φ hp hn
  intro s hs t ht hst
  exact (weak_order hg hT hr hk hb hm hw hs ht hst).mono fun x hx => ho hx

theorem entropy_trial_limit {V : ℕ → Path} {C : ℝ}
    (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T) (hr : 0 < ρ)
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
      Admissible γ L T (fun t => W (T-t)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, l1 L (V (k n) t) (W t) < ε := by
  obtain ⟨W,k,hk',hb',hl,hm,hw',ht⟩ := trial_limit hg hL hr hk hb ha hc hv hw he
  obtain ⟨hf,_,hm'⟩ := reverse_regularity hb' hl hm
  exact ⟨W,k,hk',hb',hl,
    admissible_of_physical_weak hg hL hT hr hk hf hm' (physical_of_reverse hw'),ht⟩

end Glass
