import Paper.Sections.Variation
import Paper.Sections.WaitBudget

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace Glass

variable {L T ρ : ℝ} {f g h : Profile} {p : State}

theorem l1_swap (L : ℝ) (f g : Profile) : l1 L f g = l1 L g f := by
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => norm_sub_rev _ _

theorem l1_nonneg (L : ℝ) (f g : Profile) : 0 ≤ l1 L f g :=
  integral_nonneg fun _ => norm_nonneg _

theorem l1_tri (hf : Integrable f (dx L)) (hg : Integrable g (dx L))
    (hh : Integrable h (dx L)) : l1 L f h ≤ l1 L f g + l1 L g h := by
  unfold l1
  have h₁ := (hf.sub hg).norm
  have h₂ := (hg.sub hh).norm
  simp only [Pi.sub_apply] at h₁ h₂
  rw [← integral_add h₁ h₂]
  exact integral_mono (hf.sub hh).norm (h₁.add h₂) fun x => by
    simpa only [dist_eq_norm, Pi.sub_apply, Pi.add_apply] using dist_triangle (f x) (g x) (h x)

theorem l1_zero_eq (hf : Integrable f (dx L)) (hg : Integrable g (dx L))
    (hz : l1 L f g = 0) : SliceEq L f g := by
  have he := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x => norm_nonneg _) (hf.sub hg).norm).mp hz
  filter_upwards [he] with x hx using sub_eq_zero.mp (norm_eq_zero.mp hx)

theorem l1_of_eq {f' g' : Profile} (he : SliceEq L f f') (he' : SliceEq L g g') :
    l1 L f g = l1 L f' g' := by
  apply integral_congr_ae
  filter_upwards [he,he'] with x hx hy
  rw [hx,hy]

theorem l1_tendsto {F G : ℕ → Profile} {l : Filter ℕ}
    (hF : ∀ i, Integrable (F i) (dx L)) (hG : ∀ i, Integrable (G i) (dx L))
    (hf : Integrable f (dx L)) (hg : Integrable g (dx L))
    (ha : Tendsto (fun i => l1 L (F i) f) l (𝓝 0))
    (hb : Tendsto (fun i => l1 L (G i) g) l (𝓝 0)) :
    Tendsto (fun i => l1 L (F i) (G i)) l (𝓝 (l1 L f g)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) _ (show Tendsto
    (fun i => l1 L (F i) f + l1 L (G i) g) l (𝓝 0) by simpa using ha.add hb)
  intro i
  rw [Real.dist_eq, abs_le]
  have h₁ := l1_tri hf (hF i) hg
  have h₂ := l1_tri (hF i) (hG i) hg
  have h₃ := l1_tri (hF i) hf (hG i)
  have h₄ := l1_tri hf hg (hG i)
  rw [l1_swap L f (F i)] at h₁
  rw [l1_swap L g (G i)] at h₄
  constructor <;> linarith

/-- One common refinement of the sequence filter works for all times and positions. -/
def along : Filter ℕ := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)

instance : along.NeBot := by unfold along; infer_instance

theorem along_le : along ≤ atTop := Ultrafilter.of_le _

theorem along_limit {X : Type*} [TopologicalSpace X] {K : Set X}
    (hc : IsCompact K) (F : ℕ → X) (h : ∀ i, F i ∈ K) :
    ∃ x ∈ K, Tendsto F along (𝓝 x) := by
  exact hc.ultrafilter_le_nhds' (Ultrafilter.map F (Ultrafilter.of atTop))
    (show ∀ᶠ n in along, F n ∈ K from Eventually.of_forall h)

theorem variation_limit {F : ℕ → Profile} {a : ℕ → ℝ} {r : ℝ}
    (ht : ∀ x ∈ Ioo 0 L, Tendsto (fun i => F i x) along (𝓝 (f x)))
    (ha : Tendsto a along (𝓝 r))
    (hv : ∀ i, eVariationOn (F i) (Ioo 0 L) ≤ ENNReal.ofReal (a i)) :
    eVariationOn f (Ioo 0 L) ≤ ENNReal.ofReal r := by
  by_contra! h
  obtain ⟨v,hv₁,hv₂⟩ := exists_between h
  obtain ⟨i,hi,hj⟩ := ((eVariationOn.lowerSemicontinuous_aux ht hv₂).and
    ((ENNReal.tendsto_ofReal ha).eventually (gt_mem_nhds hv₁))).exists
  exact (hi.trans_le (hv i)).not_ge (le_of_lt hj)

theorem near_limit {a : ℝ} (ha : a ∈ Icc 0 ρ) (hf : ∀ x, ‖f x - p‖ ≤ a)
    (hv : eVariationOn f (Ioo 0 L) ≤ ENNReal.ofReal (ρ-a)) : Near L p ρ f := by
  have hi := bv_slice_integrable (f := f) (L := L) (hv.trans_lt ENNReal.ofReal_lt_top).ne
  have he : eLpNorm (fun x => f x - p) ∞ (dx L) ≤ ENNReal.ofReal a := by
    have hm : AEStronglyMeasurable (fun x => f x - p) (dx L) :=
      hi.aestronglyMeasurable.sub aestronglyMeasurable_const
    rw [eLpNorm_exponent_top hm]
    exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hf)
  have htv : tv L f ≤ eVariationOn f (Ioo 0 L) :=
    iInf_le (fun t : {t : Profile // SliceEq L f t} =>
      eVariationOn t.val (Ioo 0 L)) ⟨f, EventuallyEq.rfl⟩
  refine ⟨hi,(add_le_add he (htv.trans hv)).trans_eq ?_⟩
  rw [← ENNReal.ofReal_add ha.1 (sub_nonneg.mpr ha.2), add_sub_cancel]

end Glass
