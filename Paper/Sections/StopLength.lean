import Paper.Sections.Stop
import Paper.Sections.SpaceScale
import Paper.Sections.Dilation

/-! Section 3, reduction to unit length for Proposition 2.3. -/
open MeasureTheory Set Filter
open scoped Topology
namespace Glass

theorem scale_budget {L T a r : ℝ} {p : State} {U : Path} (ha : 0 < a)
    (hu : Budget L T p r U) : Budget (a*L) (a*T) p r (dilate a U) := by
  have hm : MapsTo (fun t => t/a) (Icc 0 (a*T)) (Icc 0 T) :=
    fun _ h => ⟨div_nonneg h.1 ha.le, (div_le_iff₀ ha).mpr (by rw [mul_comm]; exact h.2)⟩
  have hn (t : ℝ) (ht : t ∈ Icc 0 (a*T)) := scale_near ha (hu.2 _ (hm ht))
  refine ⟨fun t ht => ⟨(hn t ht).1,?_⟩,hn⟩
  have hc : ContinuousWithinAt (fun s => s/a) (Icc 0 (a*T)) t :=
    (continuous_id.div_const a).continuousWithinAt
  have h := ((hu.1 _ (hm ht)).2.comp (hc.tendsto_nhdsWithin hm)).const_mul a
  change Tendsto (fun s => l1 (a*L) (fun x => U (s/a) (x/a)) (fun x => U (t/a) (x/a))) _ _
  simp only [scale_l1 ha]
  simpa only [Function.comp_def, mul_zero] using h

/-- Simultaneous dilation of space and time preserves the weak solution
conditions and the full budget in both directions. -/
theorem scaleLength {γ L T a r : ℝ} {p : State} {U : Path} (ha : 0 < a) :
    (Admissible γ (a*L) (a*T) (dilate a U) ∧ Budget (a*L) (a*T) p r (dilate a U)) ↔
      (Admissible γ L T U ∧ Budget L T p r U) := by
  constructor
  · rintro ⟨hu,hb⟩
    have ha' := inv_pos.mpr ha
    have he : dilate a⁻¹ (dilate a U) = U := by
      funext t x
      simp only [dilate, div_inv_eq_mul, mul_div_cancel_right₀ _ ha.ne']
    simpa only [inv_mul_cancel_left₀ ha.ne', he] using
      And.intro (dilate_admissible ha' hu) (scale_budget ha' hb)
  · exact fun h => ⟨dilate_admissible ha h.1,scale_budget ha h.2⟩

/-- Both the BV budget and the slice-wise entropy estimate are unchanged.
The observation time and the length acquire the same positive factor. -/
theorem stop_scale {γ L c C b₀ a : ℝ} {p : State} (h : Stop γ L p c C b₀)
    (ha : 0 < a) : Stop γ (a*L) p c C b₀ := by
  intro b hb hb' j hj hj' f hf
  have hinit := scale_near (inv_pos.mpr ha) hf
  rw [inv_mul_cancel_left₀ ha.ne'] at hinit
  obtain ⟨T,hT,hT',q,hq,U,hu,hu',hi,he,hs⟩ := h b hb hb' j hj hj' _ hinit
  refine ⟨a*T,mul_pos ha hT,?_,q,hq,dilate a U,dilate_admissible ha hu,
    scale_budget ha hu',?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left hT' ha.le).trans_eq (by ring)
  · have hi' := scale_ae (L := L) (P := fun x => U 0 x = f (x/a⁻¹)) ha hi
    change ∀ᵐ x ∂dx (a*L), U (0/a) (x/a) = f x
    rw [zero_div]
    simpa only [div_inv_eq_mul, div_mul_cancel₀ _ ha.ne'] using hi'
  · change ∀ᵐ x ∂dx (a*L), U ((a*T)/a) (x/a) = q
    rw [mul_div_cancel_left₀ _ ha.ne']
    exact scale_ae (L := L) (P := fun x => U T x = q) ha he
  intro t ht
  have ht' : t/a ∈ Icc 0 T :=
    ⟨div_nonneg ht.1 ha.le, (div_le_iff₀ ha).mpr (by rw [mul_comm]; exact ht.2)⟩
  exact scale_ae (P := fun x => |entropy γ (U (t/a) x) - entropy γ p| ≤ C*j*b^3)
    ha (hs _ ht')

theorem stop_length {γ c C b₀ : ℝ} {p : State} (h : Stop γ 1 p c C b₀)
    {L : ℝ} (hL : 0 < L) : Stop γ L p c C b₀ := by
  simpa only [mul_one] using stop_scale h hL

end Glass
