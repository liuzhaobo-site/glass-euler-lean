import Next.InitialCoordinates

/-! §4.1. Simultaneous representatives for the full and acoustic
variation budgets. The left limit at each interior point can be tested
against every a.e. representative of a continuous scalar observable. -/

open Set Filter MeasureTheory Metric
open scoped Topology
namespace Glass

private theorem interior_limit {E : Type*} [MetricSpace E] [CompleteSpace E]
    {g : ℝ → E} (hv : BoundedVariationOn g (Ioo 0 1)) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    Tendsto g (𝓝[<] x) (𝓝 (g.leftLim x)) := by
  apply tendsto_leftLim_of_tendsto
  have h := hv.exists_tendsto_left x
  rwa [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx))] at h

private theorem interior_frequently {P : ℝ → Prop} (h : ∀ᵐ y ∂dx 1, P y)
    {x : ℝ} (hx : x ∈ Ioo 0 1) : ∃ᶠ y in 𝓝[<] x, P y := by
  intro hn
  obtain ⟨a,ha,hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hn
  have he : volume (Ioo (max a 0) x) = 0 := by
    apply measure_mono_null _ (ae_iff.mp ((ae_restrict_iff' measurableSet_Ioo).mp h))
    intro y hy
    exact fun he => hs ⟨(lt_of_le_of_lt (le_max_left _ _) hy.1),hy.2⟩
      (he ⟨lt_of_le_of_lt (le_max_right _ _) hy.1,hy.2.trans hx.2⟩)
  rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at he
  exact (sub_pos.mpr (max_lt ha hx.1)).not_ge he

theorem acoustic_rep {γ ρ V : ℝ} {p : State} {f g : Profile}
    (hg : 1 < γ) (hD : closedBall p ρ ⊆ {u | Physical γ u}) (hρ : 0 ≤ ρ)
    (hfg : SliceEq 1 f g) (hb : ∀ x, ‖g x-p‖ ≤ ρ)
    (hv : eVariationOn g (Ioo 0 1) ≤ ENNReal.ofReal V) :
    ∃ g' : Profile, SliceEq 1 f g' ∧ (∀ x, Physical γ (g' x) ∧ ‖g' x-p‖ ≤ ρ) ∧
      eVariationOn g' (Ioo 0 1) ≤ ENNReal.ofReal V ∧
      ∀ (F : State → ℝ) (r : ℝ → ℝ) (A : ℝ), ContinuousOn F {u | Physical γ u} →
        (F ∘ f) =ᵐ[dx 1] r → InitialScalar r (F p) A → InitialScalar (F ∘ g') (F p) A := by
  let g' : Profile := fun x => if x ∈ Ioo (0:ℝ) 1 then g.leftLim x else p
  have he : EqOn g' g.leftLim (Ioo 0 1) := fun _ hx => ite_eq_left hx
  have hBV : BoundedVariationOn g (Ioo 0 1) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv
  have hball (x : ℝ) : g' x ∈ closedBall p ρ := by
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · rw [he hx]
      refine isClosed_closedBall.mem_of_tendsto (interior_limit hBV hx) ?_
      exact Eventually.of_forall fun y => by rw [mem_closedBall,dist_eq_norm]; exact hb y
    · rw [show g' x = p from ite_eq_right hx]
      exact mem_closedBall_self hρ
  refine ⟨g',?_,fun x => ⟨hD (hball x),by simpa only [mem_closedBall,dist_eq_norm] using hball x⟩,
    (eVariationOn.congr he).le.trans ((eVariationOn.eVariationOn_leftLim_le isOpen_Ioo).trans hv),?_⟩
  · unfold SliceEq at *
    refine hfg.trans ?_
    unfold dx
    filter_upwards [hBV.locallyBoundedVariationOn.ae_differentiableWithinAt measurableSet_Ioo,
      ae_restrict_mem measurableSet_Ioo] with x hd hx
    have hc := (hd.differentiableAt (isOpen_Ioo.mem_nhds hx)).continuousAt
    exact (he hx |>.trans (ContinuousWithinAt.leftLim_eq hc.continuousWithinAt)).symm
  intro F r A hF hr hs
  have hrBV : BoundedVariationOn r (Ioo 0 1) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs.2
  have hrep : EqOn (F ∘ g') r.leftLim (Ioo 0 1) := by
    intro x hx
    have hy := hF.continuousAt ((physical_open hg).mem_nhds (hD (hball x)))
    have ht : Tendsto g (𝓝[<] x) (𝓝 (g' x)) := by rw [he hx]; exact interior_limit hBV hx
    refine tendsto_nhds_unique_of_frequently_eq (hy.tendsto.comp ht)
      (interior_limit hrBV hx) (interior_frequently ?_ hx)
    unfold SliceEq at hfg
    filter_upwards [hfg,hr] with y h₁ h₂
    exact (congrArg F h₁.symm).trans h₂
  refine ⟨?_,(eVariationOn.congr hrep).le.trans
    ((eVariationOn.eVariationOn_leftLim_le isOpen_Ioo).trans hs.2)⟩
  intro x hx
  rw [hrep hx]
  refine le_of_tendsto ((interior_limit hrBV hx).sub_const (F p)).abs ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx)] with y hy
  exact hs.1 y hy

end Glass
