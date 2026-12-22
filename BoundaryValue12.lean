import Paper.Sections.MeanLaw

/-! Essential interior limits at either boundary of a BV slice. The
representative may depend on the slice. The trace itself is recovered
from the original solution by averages in open interior intervals. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal
namespace Glass.Boundary12
variable {L a : ℝ} {f : Profile} {u : State}

def Interior (L a : ℝ) (f : Profile) (u : State) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᵐ x ∂dx L, |x-a| < r → ‖f x-u‖ ≤ ε

theorem interior_exists (_hL : 0 < L) (ha : a = 0 ∨ a = L) (ht : tv L f < ∞) :
    ∃ u, Interior L a f u := by
  obtain ⟨⟨g,heq⟩,hg⟩ := iInf_lt_iff.mp ht
  have hv : BoundedVariationOn g (Ioo 0 L) := hg.ne
  have hm : ∃ u, Tendsto g (𝓝[Ioo 0 L] a) (𝓝 u) := by
    rcases ha with ha|ha <;> subst a
    · obtain ⟨u,hu⟩ := hv.exists_tendsto_right 0
      rw [inter_eq_left.mpr (show Ioo 0 L ⊆ Ioi 0 from fun _ hx => hx.1)] at hu
      exact ⟨u,hu⟩
    · obtain ⟨u,hu⟩ := hv.exists_tendsto_left L
      rw [inter_eq_left.mpr (show Ioo 0 L ⊆ Iio L from fun _ hx => hx.2)] at hu
      exact ⟨u,hu⟩
  obtain ⟨u,hu⟩ := hm
  refine ⟨u,fun ε he => ?_⟩
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhdsWithin_iff.mp (hu (ball_mem_nhds u he))
  refine ⟨r,hr,?_⟩
  filter_upwards [heq,ae_restrict_mem measurableSet_Ioo] with x hx hx'
  intro h
  rw [hx,← dist_eq_norm]
  exact (mem_ball.mp (hb ⟨mem_ball.mpr (by rwa [Real.dist_eq]),hx'⟩)).le

def slot (L a h : ℝ) : ℝ := if a = 0 then h else L-2*h

theorem slot_inside (ha : a = 0 ∨ a = L) {h : ℝ} (hh : 0 < h) (hl : 2*h < L) :
    slot L a h ∈ Ioo 0 (L-h) ∧ ∀ z ∈ Ioo 0 h, |slot L a h + z - a| < 2*h := by
  unfold slot
  split_ifs with h0
  · exact ⟨⟨hh,by linarith⟩,fun z hz => abs_lt.mpr
      ⟨by linarith [hz.1],by linarith [hz.2]⟩⟩
  have ha' := ha.resolve_left h0
  exact ⟨⟨by linarith,by linarith⟩,fun z hz => abs_lt.mpr
    ⟨by linarith [hz.1],by linarith [hz.2]⟩⟩

theorem Interior.near (ha : a = 0 ∨ a = L) (h : Interior L a f u)
    {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ b : ℝ, 0 < b → 2*b < L → 2*b < r →
      ∀ᵐ z ∂dx b, ‖f (slot L a b + z)-u‖ ≤ ε := by
  obtain ⟨r,hr,hr'⟩ := h ε he
  refine ⟨r,hr,fun b hb hl hbr => ?_⟩
  obtain ⟨hx,hx'⟩ := slot_inside ha hb hl
  have hm : MapsTo (fun z => slot L a b + z) (Ioo 0 b) (Ioo 0 L) := fun z hz =>
    ⟨add_pos hx.1 hz.1, (add_lt_add_right hz.2 _).trans (lt_sub_iff_add_lt.mp hx.2)⟩
  have heq := ((measurePreserving_add_left volume (slot L a b)).quasiMeasurePreserving.restrict hm).ae hr'
  filter_upwards [heq,ae_restrict_mem measurableSet_Ioo] with z hz hz'
  exact hz ((hx' z hz').trans hbr)

theorem Interior.mem (hL : 0 < L) (ha : a = 0 ∨ a = L) (h : Interior L a f u)
    {K : Set State} (hk : IsClosed K) (hv : ∀ᵐ x ∂dx L, f x ∈ K) : u ∈ K := by
  rw [← hk.closure_eq,Metric.mem_closure_iff]
  intro ε he
  obtain ⟨r,hr,hr'⟩ := h.near ha (half_pos he)
  let b := min L r / 3
  have hb : 0 < b := by unfold b; positivity
  have hl : 2*b < L := by unfold b; linarith [min_le_left L r]
  have hbr : 2*b < r := by unfold b; linarith [min_le_right L r]
  have hn : volume (Ioo (0:ℝ) b) ≠ 0 := by
    rw [Real.volume_Ioo,sub_zero]
    exact (ENNReal.ofReal_pos.mpr hb).ne'
  obtain ⟨z,_,hz,hz'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hn
    ((window_ae (slot_inside ha hb hl).1 hv).and (hr' b hb hl hbr))
  refine ⟨_,hz,?_⟩
  rw [dist_comm,dist_eq_norm]
  exact hz'.trans_lt (half_lt_self he)

theorem Interior.mean (ha : a = 0 ∨ a = L) (h : Interior L a f u)
    (hi : Integrable f (dx L)) :
    ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ b : ℝ, 0 < b → 2*b < L → 2*b < r →
      ‖rightMean b f (slot L a b) - u‖ ≤ ε := by
  intro ε he
  obtain ⟨r,hr,hr'⟩ := h.near ha he
  refine ⟨r,hr,fun b hb hl hbr => ?_⟩
  have hx := (slot_inside ha hb hl).1
  have : IsFiniteMeasure (dx b) := by unfold dx; infer_instance
  have hp := integral_mono_ae ((rightMean_inner hx hi).sub (integrable_const u)).norm
    (integrable_const ε) (hr' b hb hl hbr)
  refine (rightMean_sub_bound hb hi hx u).trans ?_
  refine (mul_le_mul_of_nonneg_left hp (inv_pos.mpr hb).le).trans_eq ?_
  rw [integral_const,smul_eq_mul,measureReal_def,dx,Measure.restrict_apply_univ,
    Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal hb.le,inv_mul_cancel_left₀ hb.ne']

end Glass.Boundary12
