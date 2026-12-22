import ShockAtom12
import Paper.Sections.WeakClosed

/-! Simultaneous Borel realizations of both spatial traces.
The right and left limits are recovered from the same sequence of strip means. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace Glass.JumpSign12
open New12
variable {γ L T ρ x h ε : ℝ} {u v p : State} {U : Path} {f : Profile}

private theorem control_mean (hh : 0 < h) (hf : Integrable f (dx L))
    (hi : Ioo x (x+h) ⊆ Ioo 0 L)
    (he : ∀ᵐ z ∂volume.restrict (Ioo x (x+h)), ‖f z-u‖ ≤ ε) :
    dist (rightMean h f x) u ≤ ε := by
  have hi' : IntegrableOn f (Ioo 0 L) := hf
  have hm := short_mean (le_add_of_nonneg_right hh.le) (hi'.mono_set hi) he
  rw [add_sub_cancel_left] at hm
  rw [dist_eq_norm,rightMean_interval hh.le]
  rw [← inv_smul_smul₀ hh.ne' u]
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hh).le,inv_mul_le_iff₀ hh,mul_comm h]
  exact hm

theorem borel_traces (hL : 0 < L) (hc : TimeContinuous L T U) :
    ∃ F G : ℝ × ℝ → State, Measurable F ∧ Measurable G ∧
      ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 L, ∀ u v, SpatialTrace L (U t) x u v →
        F (t,x) = u ∧ G (t,x) = v := by
  classical
  let d := fun n : ℕ => min (L/2) (1 / ((n : ℝ) + 1))
  have hd (n : ℕ) : 0 < d n := lt_min (by positivity) (by positivity)
  have hd' (n : ℕ) : d n < L := (min_le_left _ _).trans_lt (by linarith)
  have ht : Tendsto d atTop (𝓝 0) := by
    simpa only [min_eq_right (by positivity : (0:ℝ) ≤ L/2)] using
      (tendsto_const_nhds (x := L/2)).min (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let F := fun n : ℕ => (strip (L-d n) T).piecewise
    (fun z => rightMean (d n) (U z.1) z.2) (fun _ => (0 : State))
  have hF (n : ℕ) : StronglyMeasurable (F n) :=
    ((rightMean_strip_continuous (hd n) (hd' n) hc).measurable_piecewise
      continuousOn_const (measurableSet_Ioo.prod measurableSet_Ioo)).stronglyMeasurable
  let G (n : ℕ) (z : ℝ × ℝ) := F n (z.1,z.2 - d n)
  have hG (n : ℕ) : StronglyMeasurable (G n) :=
    (hF n).comp_measurable (measurable_fst.prodMk (measurable_snd.sub measurable_const))
  refine ⟨fun z => limUnder atTop (fun n => G n z),fun z => limUnder atTop (fun n => F n z),
    (StronglyMeasurable.limUnder (l := atTop) hG).measurable,
    (StronglyMeasurable.limUnder (l := atTop) hF).measurable,?_⟩
  intro t h₀ x hx u v hs
  have hf := (hc _ (Ioo_subset_Icc_self h₀)).1
  have hpair (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, dist (G n (t,x)) u < ε ∧ dist (F n (t,x)) v < ε := by
    obtain ⟨a,b,ha,hb,hx',hs'⟩ := hs _ (half_pos hε)
    filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hx'.1)),
      ht.eventually (gt_mem_nhds (sub_pos.mpr hx'.2))] with n hl hr
    have hl' : a < x-d n := by linarith only [hl]
    have hr' : x+d n < b := by linarith only [hr]
    have hg : (t,x-d n) ∈ strip (L-d n) T :=
      ⟨h₀,ha.trans_lt hl',sub_lt_sub_right hx.2 _⟩
    have hg' : (t,x) ∈ strip (L-d n) T := ⟨h₀,hx.1,lt_sub_iff_add_lt.mpr (hr'.trans_le hb)⟩
    simp only [G,F,piecewise_eq_of_mem _ _ _ hg,piecewise_eq_of_mem _ _ _ hg']
    constructor
    · have hi : Ioo (x-d n) (x-d n+d n) ⊆ Ioo 0 L :=
        Ioo_subset_Ioo (ha.trans hl'.le) (by rw [sub_add_cancel]; exact hx.2.le)
      refine lt_of_le_of_lt (control_mean (hd n) hf hi ?_) (half_lt_self hε)
      filter_upwards [ae_mono (Measure.restrict_mono hi le_rfl) hs',
        ae_restrict_mem measurableSet_Ioo] with z hz hz'
      rw [sub_add_cancel] at hz'
      exact (hz ⟨hl'.trans hz'.1,hz'.2.trans hx'.2⟩).1 hz'.2
    · have hi : Ioo x (x+d n) ⊆ Ioo 0 L := Ioo_subset_Ioo hx.1.le (hr'.le.trans hb)
      refine lt_of_le_of_lt (control_mean (hd n) hf hi ?_) (half_lt_self hε)
      filter_upwards [ae_mono (Measure.restrict_mono hi le_rfl) hs',
        ae_restrict_mem measurableSet_Ioo] with z hz hz'
      exact (hz ⟨hx'.1.trans hz'.1,hz'.2.trans hr'⟩).2 hz'.1
  exact ⟨(Metric.tendsto_nhds.mpr fun ε hε => (hpair ε hε).mono fun _ h => h.1).limUnder_eq,
    (Metric.tendsto_nhds.mpr fun ε hε => (hpair ε hε).mono fun _ h => h.2).limUnder_eq⟩

end Glass.JumpSign12
