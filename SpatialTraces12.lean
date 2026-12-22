import TraceVelocity12
import Paper.Sections.NearRep

/-! A single BV representative gives pointwise one-sided limits at every
interior point and the matching essential traces of the original slice. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass.JumpSign12

variable {L ρ : ℝ} {p : State} {f g : Profile}

def RegulatedAt (g : Profile) (x : ℝ) (u v : State) : Prop :=
  Tendsto g (𝓝[<] x) (𝓝 u) ∧ Tendsto g (𝓝[>] x) (𝓝 v)

theorem RegulatedAt.sides {x : ℝ} {u v : State} (h : RegulatedAt g x u v)
    {η : ℝ} (he : 0 < η) :
    ∃ a b, x ∈ Ioo a b ∧ ∀ z ∈ Ioo a b,
      (z < x → ‖g z-u‖ ≤ η) ∧ (x < z → ‖g z-v‖ ≤ η) := by
  obtain ⟨a,ha,ha'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (h.1 (ball_mem_nhds u he))
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.2 (ball_mem_nhds v he))
  refine ⟨a,b,⟨ha,hb⟩,fun z hz => ⟨fun ht => ?_,fun ht => ?_⟩⟩
  · rw [← dist_eq_norm]
    exact (mem_ball.mp (ha' ⟨hz.1,ht⟩)).le
  · rw [← dist_eq_norm]
    exact (mem_ball.mp (hb' ⟨ht,hz.2⟩)).le

theorem RegulatedAt.trace {x : ℝ} {u v : State} (h : RegulatedAt g x u v)
    (hx : x ∈ Ioo 0 L) (heq : SliceEq L f g) : SpatialTrace L f x u v := by
  intro η he
  obtain ⟨a,b,hab,hs⟩ := h.sides he
  refine ⟨max 0 a,min L b,le_max_left _ _,min_le_left _ _,
    ⟨max_lt hx.1 hab.1,lt_min hx.2 hab.2⟩,?_⟩
  filter_upwards [heq] with z hz
  intro h'
  rw [hz]
  exact hs z ⟨(max_lt_iff.mp h'.1).2,(lt_min_iff.mp h'.2).2⟩

theorem near_traces (hr : 0 < ρ) (hb : Near L p ρ f) :
    ∃ g : Profile, SliceEq L f g ∧ ∀ x ∈ Ioo 0 L,
      ∃ u ∈ closedBall p ρ, ∃ v ∈ closedBall p ρ, RegulatedAt g x u v := by
  obtain ⟨g,heq,a,_,ha,hp,hv⟩ := near_rep hr zero_lt_one hb
  have hb' : BoundedVariationOn g (Ioo 0 L) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv
  have hmem : ∀ z, g z ∈ closedBall p ρ := fun z => by
    rw [mem_closedBall,dist_eq_norm]
    exact (hp z).trans ha
  refine ⟨g,heq,fun x hx => ?_⟩
  obtain ⟨u,hu⟩ := hb'.exists_tendsto_left x
  obtain ⟨v,hv⟩ := hb'.exists_tendsto_right x
  rw [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx.1 hx.2))] at hu hv
  exact ⟨u,isClosed_closedBall.mem_of_tendsto hu (Eventually.of_forall hmem),
    v,isClosed_closedBall.mem_of_tendsto hv (Eventually.of_forall hmem),hu,hv⟩

end Glass.JumpSign12
